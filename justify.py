#!/usr/bin/env python3
"""minH end-to-end: all justifications of subsumptions in an EL+/EL++ ontology.

Examples
--------
    python3 justify.py --ontology workspace/test/test.owl --subsumption "7 6" --subsumption "7 5"
    python3 justify.py -o my.owl -s "Heart Organ" --output-dir results/heart --timeout-ms 0

Input
    --ontology      an ontology in OWL 2 functional-style syntax (EL / EL+ / EL++).
    --subsumption   "SubClass SuperClass"; class names may be full IRIs (<...> or bare),
                    prefixed names (ex:Heart) or IRI fragments (Heart). Repeatable;
                    --queries FILE reads one subsumption per line.

Output (in --output-dir, default: ./minH_output)
    justifications.txt   all justifications, as the original axioms
    justifications.json  the same, machine readable (also printed with --json)
    ignored_axioms.txt   axioms outside the supported fragment (not used for reasoning)
    work/                staged ontology, minH data, CNF encodings and SAT logs
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import signal
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from src.pipeline import Justifier, PipelineError, write_results  # noqa: E402
from src.staging import StagingError  # noqa: E402


def parse_pair(text: str):
    # <IRI> tokens are taken verbatim; otherwise names are separated by spaces or commas
    parts = re.findall(r'<[^>]*>|[^\s,<>]+', text)
    if len(parts) != 2:
        raise argparse.ArgumentTypeError(
            f'a subsumption is "SubClass SuperClass" (two class names), got {text!r}')
    return parts


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('-o', '--ontology', required=True, help='ontology file (OWL functional-style syntax)')
    ap.add_argument('-s', '--subsumption', action='append', type=parse_pair, default=[],
                    metavar='"SUB SUPER"', help='subsumption to justify (repeatable)')
    ap.add_argument('-q', '--queries', help='file with one "SUB SUPER" subsumption per line')
    ap.add_argument('--output-dir', default='minH_output', help='output directory (default: minH_output)')
    ap.add_argument('--timeout-ms', type=int, default=60000,
                    help='time limit of the resolution step per subsumption, 0 = none (default: 60000)')
    ap.add_argument('--json', action='store_true', help='print the result as JSON on stdout')
    ap.add_argument('--keep-work', action='store_true',
                    help='keep the intermediate files (work/) after a successful run')
    ap.add_argument('--verbose', action='store_true', help='show the output of the minH core')
    args = ap.parse_args(argv)
    # SIGTERM (e.g. Cancel in the Protégé plugin) exits normally, so that the
    # cleanup code runs (ELK's intermediate files are moved out of pakages/elk-tools)
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))

    pairs = list(args.subsumption)
    if args.queries:
        for lineno, line in enumerate(Path(args.queries).read_text(encoding='utf-8').splitlines(), 1):
            # '#' after whitespace starts a comment ('#' inside an <IRI> is kept)
            line = re.sub(r'(^|\s)#.*$', '', line).strip()
            if not line:
                continue
            try:
                pairs.append(parse_pair(line))
            except argparse.ArgumentTypeError as exc:
                ap.error(f'{args.queries}, line {lineno}: {exc}')
    if not pairs:
        ap.error('give at least one --subsumption (or --queries FILE)')
    if not Path(args.ontology).is_file():
        ap.error(f'ontology file not found: {args.ontology}')

    out = Path(args.output_dir)
    out.mkdir(parents=True, exist_ok=True)
    work = out / 'work'
    if work.exists():
        shutil.rmtree(work)
    t0 = time.time()
    try:
        justifier = Justifier(args.ontology, work, verbose=args.verbose)
    except StagingError as exc:
        print(f'error: cannot read the ontology: {exc}', file=sys.stderr)
        return 2
    except (PipelineError, Exception) as exc:  # noqa: BLE001
        log = work / 'minH.log'
        print(f'error: preprocessing failed: {exc!r}' + (f' (see {log})' if log.exists() else ''),
              file=sys.stderr)
        return 1
    shutil.copy(work / 'ignored_axioms.txt', out / 'ignored_axioms.txt')

    results = []
    for sub, sup in pairs:
        try:
            r = justifier.justify(sub, sup, timeout_ms=args.timeout_ms)
        except Exception as exc:  # noqa: BLE001
            from src.pipeline import QueryResult
            r = QueryResult(sub, sup, status='error', message=f'internal error: {exc!r}')
        results.append(r)
        if not args.json:
            print(f'{sub} ⊑ {sup}: {r.status}, {len(r.justifications)} justification(s)'
                  + (f' — {r.message}' if r.message else ''))
    data = write_results(justifier, results, out)
    data['seconds'] = round(time.time() - t0, 3)
    (out / 'justifications.json').write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding='utf-8')
    if args.json:
        print(json.dumps(data, indent=2, ensure_ascii=False))
    else:
        print()
        print((out / 'justifications.txt').read_text(encoding='utf-8'), end='')
        print(f'\nresults written to {out}/justifications.txt and {out}/justifications.json')
    if not args.keep_work and all(r.status != 'error' for r in results):
        shutil.rmtree(work, ignore_errors=True)
    return 1 if any(r.status == 'error' for r in results) else 0


if __name__ == '__main__':
    raise SystemExit(main())
