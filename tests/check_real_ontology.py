#!/usr/bin/env python3
"""Soundness and minimality check of minH on a real (large) ontology.

    python3 tests/check_real_ontology.py ONTOLOGY.owl --queries 20 --seed 0

Samples entailed subsumptions A ⊑ B between class names (A ≠ B), computes all
their justifications with the end-to-end pipeline, and checks with the
independent reasoner of tests/el_oracle.py that every justification entails
A ⊑ B and that no axiom can be removed from it. (Completeness cannot be
established by brute force at this size; see tests/fuzz.py for that.)
"""

from __future__ import annotations

import argparse
import random
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))

from el_oracle import entails  # noqa: E402
from src.pipeline import Justifier  # noqa: E402
from src.staging import _Stager, read_document  # noqa: E402


def oracle_axioms(staged, original_indexes):
    """Original axioms -> oracle axioms (via their staged EL+ rewriting)."""
    import re
    out = []
    by_orig = {}
    for line, origins in staged.staged:
        for orig in origins:
            by_orig.setdefault(orig, []).append(line)
    for o in original_indexes:
        for line in by_orig[o]:
            out.append(parse_staged(line))
    return out


def parse_staged(line):
    import re
    tokens = re.findall(r'\(|\)|<[^>]*>|[A-Za-z]+', line)
    pos = 0

    def expr():
        nonlocal pos
        tok = tokens[pos]
        if tok.startswith('<'):
            pos += 1
            return ('n', tok[1:-1])
        head = tok
        pos += 2  # head (
        args = []
        while tokens[pos] != ')':
            args.append(expr())
        pos += 1
        return (head, args)

    head, args = expr()
    if head == 'SubClassOf':
        return ('sub', conv(args[0]), conv(args[1]))
    if head == 'EquivalentClasses':
        return ('equiv', tuple(conv(a) for a in args))
    if head == 'SubObjectPropertyOf':
        if args[0][0] == 'ObjectPropertyChain':
            return ('chain', tuple(a[1] for a in args[0][1]), args[1][1])
        return ('rsub', args[0][1], args[1][1])
    raise ValueError(line)


def conv(e):
    if e[0] == 'n':
        return e
    head, args = e
    if head == 'ObjectIntersectionOf':
        return ('and', tuple(conv(a) for a in args))
    if head == 'ObjectSomeValuesFrom':
        return ('some', args[0][1], conv(args[1]))
    raise ValueError(e)


def key(axiom_text):
    import re
    return re.sub(r'\s+', '', axiom_text)


def run_numjust(jar, ontology, pairs, tmp):
    """{(A, B): set of justifications (frozensets of whitespace-free axiom texts)}."""
    import subprocess
    q = Path(tmp) / 'numjust_queries.txt'
    res = Path(tmp) / 'numjust_result.txt'
    q.write_text(''.join(f'{a} {b}\n' for a, b in pairs))
    proc = subprocess.run(['java', '-jar', jar, ontology, str(q), str(res)], check=True,
                          capture_output=True, text=True, timeout=3600)
    # stdout: "query： A B" then "num justification： N" for every query; the result file
    # only lists the queries with two or more justifications
    import re
    out = {}
    current = None
    for line in proc.stdout.splitlines():
        m = re.match(r'^query\W+(\S+)\s+(\S+)\s*$', line)
        if m:
            current = (m.group(1), m.group(2))
        m = re.match(r'^num justification\W+(\d+)', line)
        if m and current:
            out[current] = int(m.group(1))
    for line in res.read_text().splitlines():
        if not line.strip():
            continue
        query, _, rest = line.partition(',')
        import re
        names = re.findall(r'<([^>]*)>', query)
        justs = set()
        for part in rest.split('\t,'):
            axioms = frozenset(key(x) for x in part.split('\t') if x.strip(' ,'))
            if axioms:
                justs.add(axioms)
        out[(names[0], names[1])] = justs
    return out


def compare_numjust(ours, ref):
    """ref is a set of justifications, or their number when numOfJust only gave a count."""
    if isinstance(ref, int):
        return len(ours) == ref
    return ours == ref


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('ontology')
    ap.add_argument('--queries', type=int, default=20)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--timeout-ms', type=int, default=60000)
    ap.add_argument('--sample', type=int, default=0,
                    help='with --numjust: screen this many subsumptions and check those with '
                         'several justifications first')
    ap.add_argument('--numjust', default=None,
                    help='numOfJust.jar (ELK-proof based enumerator): also compare the complete '
                         'sets of justifications with it')
    args = ap.parse_args()
    rng = random.Random(args.seed)
    with tempfile.TemporaryDirectory() as tmp:
        t0 = time.time()
        j = Justifier(args.ontology, Path(tmp) / 'work')
        print(f'preprocessing: {time.time() - t0:.1f}s, {len(j.staged.originals)} axioms, '
              f'{len(j.staged.ignored)} ignored')
        tr = j.tracer
        names = {v: k for k, v in j.staged.class2staged.items()}
        cid = {k: v for k, v in tr.concepts2id.items() if k in names}
        id2name = {str(v): k for k, v in cid.items()}
        pairs = [(id2name[a], id2name[b]) for b in id2name for a in tr.M.get(b, ())
                 if a in id2name and a != b]
        rng.shuffle(pairs)
        bad = 0
        stats = []
        reference = {}
        if args.numjust:
            sample = pairs[:max(args.sample, args.queries)]
            reference = run_numjust(args.numjust, args.ontology,
                                    [(names[a], names[b]) for a, b in sample], tmp)
            # queries with several justifications first (the interesting ones)
            sample.sort(key=lambda p: isinstance(reference.get((names[p[0]], names[p[1]]), 1), int))
            pairs = sample
        for a, b in pairs[:args.queries]:
            r = j.justify(names[a], names[b], timeout_ms=args.timeout_ms)
            ok = r.status == 'ok' and r.justifications
            problems = []
            for js in r.justifications:
                axioms = oracle_axioms(j.staged, js)
                if not entails(axioms, a, b):
                    problems.append(('not entailing', js))
                    continue
                for drop in js:
                    rest = oracle_axioms(j.staged, [x for x in js if x != drop])
                    if entails(rest, a, b):
                        problems.append(('not minimal', js))
                        break
            if args.numjust:
                ours = {frozenset(key(j.original_axiom(i)) for i in js) for js in r.justifications}
                ref = reference.get((names[a], names[b]))
                if ref is None:
                    problems.append(('no numOfJust result', None))
                elif not compare_numjust(ours, ref):
                    problems.append(('differs from numOfJust', len(ours),
                                     ref if isinstance(ref, int) else len(ref)))
            sizes = [len(x) for x in r.justifications]
            stats.append((len(sizes), r.seconds))
            print(f'{names[a]} ⊑ {names[b]}: {r.status} {len(sizes)} justifications sizes={sizes} '
                  f'{r.seconds:.1f}s' + (f'  PROBLEMS: {problems}' if problems or not ok else ''))
            if problems or not ok:
                bad += 1
        print(f'queries={len(stats)} failing={bad} '
              f'justifications={sum(s[0] for s in stats)} time={sum(s[1] for s in stats):.1f}s')
        return 1 if bad else 0


if __name__ == '__main__':
    raise SystemExit(main())
