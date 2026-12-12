"""End-to-end computation of all justifications of subsumptions with minH.

    ontology (OWL functional syntax, EL++)  +  subsumptions A ⊑ B
        │  1. staging (src/staging.py): EL+ rewriting, safe names, axiom map
        │  2. preprocessing (minH core): normalization, ELK classification,
        │     hypergraph
        │  3. tracing (minH core, trace_inference_rules): the Horn clauses of
        │     the hypergraph-based inference rules, answer literals, goal
        │  4. CNF files (encoding.cnf / .assumptions / .q), as in ForMod
        │  5. resolution: pakages/resolution/cnf_to_module_tool.jar
        │     (SAT-based resolution of pinpointing-experiments, no Docker)
        │  6. decoding: SAT literal -> minH axiom id -> staged axiom ->
        │     original axiom; non-minimal images are removed
        ▼
    all justifications, as sets of the original axioms

The minH core uses paths relative to the repository root and writes its ELK
intermediates to pakages/elk-tools/; this module runs it from the repository
root under a unique ontology name and moves those intermediates into the run's
work directory afterwards.
"""

from __future__ import annotations

import contextlib
import json
import os
import shutil
import subprocess
import sys
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path

from src.staging import OWL_NS, StagedOntology, expand_iri, map_justifications, stage_ontology

REPO_ROOT = Path(__file__).resolve().parent.parent
RESOLUTION_JAR = REPO_ROOT / 'pakages' / 'resolution' / 'cnf_to_module_tool.jar'
ELK_DIR = REPO_ROOT / 'pakages' / 'elk-tools'


class PipelineError(RuntimeError):
    pass


# resolution strategy of the SAT tool (THRESHOLD, BOTTOM_UP or TOP_DOWN). BOTTOM_UP:
# THRESHOLD found nothing on a small cyclic CNF (tests/test_minh.py), and on NCI and
# GALEN both give the same justifications in about the same time.
DEFAULT_SELECTION = 'BOTTOM_UP'


@dataclass
class QueryResult:
    sub: str
    sup: str
    status: str = 'ok'               # ok | not_entailed | trivial | timeout | error
    justifications: list = field(default_factory=list)   # list of sorted lists of original indexes
    message: str = ''
    seconds: float = 0.0
    complete: bool = True            # False if the SAT enumeration did not finish


@contextlib.contextmanager
def _in_repo_root():
    old = os.getcwd()
    os.chdir(REPO_ROOT)
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    try:
        yield
    finally:
        os.chdir(old)


@contextlib.contextmanager
def _redirect_output(log_file):
    """Send the core's (very verbose) stdout/stderr, including that of child
    processes such as ELK, to a log file."""
    if log_file is None:
        yield
        return
    sys.stdout.flush()
    sys.stderr.flush()
    saved_out, saved_err = os.dup(1), os.dup(2)
    with open(log_file, 'a', encoding='utf-8') as f:
        os.dup2(f.fileno(), 1)
        os.dup2(f.fileno(), 2)
        try:
            with contextlib.redirect_stdout(f), contextlib.redirect_stderr(f):
                yield
                sys.stdout.flush()
        finally:
            os.dup2(saved_out, 1)
            os.dup2(saved_err, 2)
            os.close(saved_out)
            os.close(saved_err)


class Justifier:
    """Preprocess an ontology once, then compute justifications of subsumptions."""

    def __init__(self, ontology_file, work_dir, verbose=False):
        self.ontology_file = Path(ontology_file).resolve()
        self.work_dir = Path(work_dir).resolve()
        self.work_dir.mkdir(parents=True, exist_ok=True)
        self.log_file = None if verbose else self.work_dir / 'minH.log'
        if not RESOLUTION_JAR.is_file():
            raise PipelineError(f'resolution jar not found: {RESOLUTION_JAR}')

        # 1. staging
        self.onto_dir = self.work_dir / 'staged'
        self.onto_dir.mkdir(exist_ok=True)
        self.name = 'minh_' + uuid.uuid4().hex[:12]
        self.staged: StagedOntology = stage_ontology(self.ontology_file,
                                                     self.onto_dir / f'{self.name}.owl')
        self._write_staging_report()

        # 2. preprocessing (minH core)
        self.tracer = None
        self.relation2id = {}
        if any(True for _ in self.staged.staged):
            t0 = time.time()
            with _in_repo_root(), _redirect_output(self.log_file):
                from minH import trace_inference
                try:
                    self.tracer = trace_inference(str(self.onto_dir) + '/', self.name)
                finally:
                    elk_out = self.onto_dir / 'data' / 'elk'
                    elk_out.mkdir(parents=True, exist_ok=True)
                    for f in ELK_DIR.glob(f'{self.name}*'):
                        shutil.move(str(f), elk_out / f.name)
            with open(self.onto_dir / 'data' / 'relation2id.json') as f:
                self.relation2id = json.load(f)
            self.preprocessing_seconds = time.time() - t0
        else:
            self.preprocessing_seconds = 0.0

    # ------------------------------------------------------------------
    def _write_staging_report(self):
        with open(self.work_dir / 'staged_axioms.tsv', 'w', encoding='utf-8') as f:
            f.write('staged_index\toriginal_indexes\tstaged_axiom\n')
            for i, (line, origins) in enumerate(self.staged.staged):
                f.write(f'{i}\t{",".join(map(str, origins))}\t{line}\n')
        with open(self.work_dir / 'names.tsv', 'w', encoding='utf-8') as f:
            for iri, n in self.staged.class2staged.items():
                f.write(f'{n}\tclass\t{iri}\n')
            for iri, n in self.staged.role2staged.items():
                f.write(f'{n}\tobject_property\t{iri}\n')
        with open(self.work_dir / 'ignored_axioms.txt', 'w', encoding='utf-8') as f:
            for o in self.staged.ignored:
                f.write(f'{o.text}\t# {o.reason}\n')

    def original_axiom(self, index):
        return self.staged.originals[index].text

    # ------------------------------------------------------------------
    def _literal_to_staged(self, key):
        """minH clause key of an answer literal -> staged axiom index."""
        if isinstance(key, int):
            return key
        if isinstance(key, str) and key.startswith('duplicate'):
            return int(key[len('duplicate'):])
        if isinstance(key, str) and key.startswith('c'):
            id2role = {v: k for k, v in self.relation2id.items()}
            for (r, s, t), cid in self.tracer.trs2id.items():
                if cid == key:
                    return self.staged.chain_index(id2role[r], id2role[s], id2role[t])
        raise PipelineError(f'cannot map answer literal key {key!r} to an axiom')

    def justify(self, sub, sup, timeout_ms=60000, keep_files=True,
                selection=DEFAULT_SELECTION) -> QueryResult:
        t0 = time.time()
        res = QueryResult(sub, sup)
        top, bottom = OWL_NS + 'Thing', OWL_NS + 'Nothing'
        ea, eb = (expand_iri(n.strip(), self.staged.prefixes) for n in (sub, sup))
        if eb == top or ea == bottom or ea == eb:
            res.status, res.justifications = 'trivial', [[]]
            res.message = ('the subsumption holds in every ontology: '
                           'the only justification is the empty set')
            return res
        if ea == top or eb == bottom:
            res.status = 'not_entailed'
            res.message = ('the subsumption is not entailed by the supported axioms '
                           '(axioms with owl:Thing / owl:Nothing are not used)')
            return res
        a, b = self.staged.resolve_class(sub), self.staged.resolve_class(sup)
        for name, staged in ((sub, a), (sup, b)):
            if staged is None:
                res.status = 'error'
                res.message = f'unknown class {name!r} (not used in any axiom of the ontology)'
                return res
        if a == b:
            res.status, res.justifications = 'trivial', [[]]
            res.message = 'A ⊑ A holds in every ontology: the only justification is the empty set'
            return res
        tracer = self.tracer
        if tracer is None or a not in tracer.concepts2id or b not in tracer.concepts2id:
            res.status = 'not_entailed'
            res.message = 'the subsumption is not entailed by the supported axioms'
            return res
        ida, idb = str(tracer.concepts2id[a]), str(tracer.concepts2id[b])
        if ida not in tracer.M.get(idb, ()):
            res.status = 'not_entailed'
            res.message = 'the subsumption is not entailed by the supported axioms'
            return res

        self._queries = getattr(self, '_queries', 0) + 1
        qroot = self.work_dir / 'queries' / str(self._queries)
        qdir = qroot / 'cnf'      # the jar copies this folder: keep its output elsewhere
        qdir.mkdir(parents=True, exist_ok=True)

        # 3. tracing
        with _in_repo_root(), _redirect_output(self.log_file):
            tracer.clear_trace_data()
            clauses, answer_literals, goal_ids = tracer.trace_inference_rules([[ida, idb]], type='indexed')
        goal = goal_ids[0]
        id2key = {v: k for k, v in tracer.rules2id.items()}

        # literal -> staged axiom index
        lit2staged = {}
        for lit in answer_literals:
            lit2staged[str(lit)] = self._literal_to_staged(id2key[str(lit)])

        # 4. CNF files
        with open(qdir / 'encoding.cnf', 'w') as f:
            for con, premise_sets in clauses.items():
                for ps in sorted({frozenset(p) for p in premise_sets}, key=sorted):
                    f.write(''.join(f'-{p} ' for p in sorted(ps, key=int)) + f'{con} 0\n')
        with open(qdir / 'encoding.assumptions', 'w') as f:
            f.write(' '.join(sorted(lit2staged, key=int)) + ' 0\n')
        with open(qdir / 'encoding.q', 'w') as f:
            f.write(f'{goal}\n')
        with open(qdir / 'approximate_module.txt', 'w', encoding='utf-8') as f:
            for lit in sorted(lit2staged, key=int):
                f.write(f'{lit}: {self.staged.staged[lit2staged[lit]][0]}\n')

        # 5. resolution (SAT)
        sat_dir = qroot / 'sat'
        cmd = ['java', '-jar', str(RESOLUTION_JAR), '--cnf-folder', str(qdir),
               '--output-dir', str(sat_dir), '--query-id', '0',
               '--timeout-ms', str(timeout_ms), '--selection', selection]
        t_sat = time.time()
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True,
                                  timeout=None if not timeout_ms else timeout_ms / 1000 + 120)
        except subprocess.TimeoutExpired:
            proc = None
        if proc is not None:
            (qroot / 'resolution.log').write_text(proc.stdout + proc.stderr, encoding='utf-8')
        if proc is None or proc.returncode != 0:
            res.seconds = time.time() - t0
            # when its time limit runs out before the first justification, the
            # tool writes no all_justifications.list and exits with an error
            if timeout_ms and (proc is None or time.time() - t_sat >= timeout_ms / 1000):
                res.status, res.complete = 'timeout', False
                res.message = (f'the resolution step found no justification within {timeout_ms} ms '
                               '(raise --timeout-ms)')
            else:
                res.status = 'error'
                res.message = 'the resolution step failed, see ' + str(qroot / 'resolution.log')
            return res

        # 6. decoding
        raw = sat_dir / 'sat_output'
        out2lit = {}
        for line in (raw / 'axiom_index').read_text().splitlines():
            parts = line.split()
            if len(parts) == 2:
                out2lit[parts[0]] = parts[1]
        staged_justs = []
        jl = raw / 'all_justifications.list'
        if jl.exists():
            for line in jl.read_text().splitlines():
                parts = line.split('\t')
                if len(parts) == 3:
                    staged_justs.append({lit2staged[out2lit[i]] for i in parts[2].split()})
        record = {}
        if (sat_dir / 'record.csv').exists():
            import csv
            with open(sat_dir / 'record.csv', newline='') as f:
                record = next(csv.DictReader(f), {})
        if record.get('didTimeOut', 'FALSE').upper() == 'TRUE':
            res.complete = False
            res.status = 'timeout'
            res.message = 'the resolution step timed out: the list of justifications may be incomplete'
        res.justifications = [sorted(j) for j in map_justifications(staged_justs, self.staged)]
        if not res.justifications and res.status == 'ok':
            res.status = 'error'
            res.message = 'no justification found for an entailed subsumption (internal error)'
        res.seconds = time.time() - t0
        if not keep_files:
            shutil.rmtree(qroot, ignore_errors=True)
        return res


def write_results(justifier: Justifier, results, output_dir):
    output_dir = Path(output_dir)
    data = {
        'ontology': str(justifier.ontology_file),
        'axioms': len(justifier.staged.originals),
        'ignored_axioms': [{'axiom': o.text, 'reason': o.reason} for o in justifier.staged.ignored],
        'imports_not_followed': list(justifier.staged.imports),
        'queries': [],
    }
    lines = []
    for r in results:
        q = {'subsumption': [r.sub, r.sup], 'status': r.status, 'message': r.message,
             'complete': r.complete, 'seconds': round(r.seconds, 3),
             'justifications': [[justifier.original_axiom(i) for i in j] for j in r.justifications]}
        data['queries'].append(q)
        lines.append(f'Subsumption: {r.sub} SubClassOf {r.sup}')
        lines.append(f'status={r.status} justifications={len(r.justifications)}'
                     + (f'  ({r.message})' if r.message else ''))
        for k, j in enumerate(r.justifications, 1):
            lines.append(f'Justification {k} | size={len(j)}')
            for i in j:
                lines.append(f'  {justifier.original_axiom(i)}')
        lines.append('')
    if justifier.staged.ignored:
        lines.append(f'Note: {len(justifier.staged.ignored)} axiom(s) outside the supported EL+ '
                     f'fragment were ignored, see ignored_axioms.txt')
    if justifier.staged.imports:
        lines.append('Note: imports are not followed (merge the imports closure into one file '
                     'first): ' + ', '.join(justifier.staged.imports))
    (output_dir / 'justifications.json').write_text(json.dumps(data, indent=2, ensure_ascii=False),
                                                    encoding='utf-8')
    (output_dir / 'justifications.txt').write_text('\n'.join(lines) + '\n', encoding='utf-8')
    return data
