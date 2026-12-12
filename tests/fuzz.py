#!/usr/bin/env python3
"""Differential testing of the end-to-end pipeline against tests/el_oracle.py.

    python3 tests/fuzz.py --profile el --cases 50 --seed 1

For each random ontology, every entailed subsumption between class names (up to
--queries of them) and one non-entailed one are answered by minH and by the
oracle (EL+ completion + hitting-set tree); the sets of justifications must be
identical. Failing cases are saved under --save for inspection.
"""

from __future__ import annotations

import argparse
import random
import shutil
import sys
import tempfile
import traceback
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))

from el_oracle import all_justifications, classify, entails  # noqa: E402
from random_ontology import random_ontology, to_functional, write_ontology  # noqa: E402
from src.pipeline import Justifier  # noqa: E402


def run_case(seed, profile, n_classes, n_roles, n_axioms, max_queries, work_root, timeout_ms=60000):
    rng = random.Random(seed)
    classes, roles, axioms = random_ontology(rng, n_classes, n_roles, n_axioms, profile)
    owl = Path(work_root) / f'case_{seed}.owl'
    write_ontology(owl, classes, roles, axioms)
    sub = classify(axioms)
    entailed = [(a, b) for a in classes for b in classes if a != b and b in sub.get(a, ())]
    rng.shuffle(entailed)
    queries = entailed[:max_queries]
    non = [(a, b) for a in classes for b in classes if a != b and (a, b) not in set(entailed)]
    if non:
        queries.append(rng.choice(non))
    problems = []
    if not queries:
        return problems, 0
    j = Justifier(owl, Path(work_root) / f'work_{seed}')
    for a, b in queries:
        expected = {frozenset(x) for x in all_justifications(axioms, a, b)}
        try:
            r = j.justify(a, b, timeout_ms=timeout_ms)
            got = {frozenset(x) for x in r.justifications}
            status = r.status
        except Exception:  # noqa: BLE001
            problems.append((a, b, 'exception', traceback.format_exc()))
            continue
        if expected != got:
            detail = []
            for m in sorted(expected - got, key=len):
                detail.append('missing: ' + ' | '.join(to_functional(axioms[i]) for i in sorted(m)))
            for e in sorted(got - expected, key=len):
                ok = entails([axioms[i] for i in e], a, b)
                detail.append(('extra(non-minimal): ' if ok else 'extra(NOT ENTAILING): ')
                              + ' | '.join(to_functional(axioms[i]) for i in sorted(e)))
            problems.append((a, b, status, '\n    '.join(detail)))
    return problems, len(queries)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--profile', default='el')
    ap.add_argument('--cases', type=int, default=20)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--classes', type=int, default=6)
    ap.add_argument('--roles', type=int, default=2)
    ap.add_argument('--axioms', type=int, default=8)
    ap.add_argument('--queries', type=int, default=4)
    ap.add_argument('--save', default=None, help='directory for failing ontologies')
    ap.add_argument('--stop', action='store_true', help='stop at the first failing case')
    args = ap.parse_args()
    failing, nq = [], 0
    with tempfile.TemporaryDirectory() as tmp:
        for seed in range(args.seed, args.seed + args.cases):
            problems, k = run_case(seed, args.profile, args.classes, args.roles, args.axioms,
                                   args.queries, tmp)
            nq += k
            if problems:
                failing.append(seed)
                print(f'--- seed {seed}: {len(problems)} failing queries')
                print(Path(tmp, f'case_{seed}.owl').read_text())
                for a, b, status, detail in problems:
                    print(f'  {a} ⊑ {b} [{status}]\n    {detail}')
                if args.save:
                    Path(args.save).mkdir(parents=True, exist_ok=True)
                    shutil.copy(Path(tmp, f'case_{seed}.owl'), Path(args.save, f'{args.profile}_{seed}.owl'))
                if args.stop:
                    break
            shutil.rmtree(Path(tmp, f'work_{seed}'), ignore_errors=True)
    print(f'profile={args.profile} cases={args.cases} queries={nq} failing_cases={len(failing)} {failing}')
    return 1 if failing else 0


if __name__ == '__main__':
    raise SystemExit(main())
