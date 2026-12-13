"""Tests of the end-to-end justification computation (run: python3 -m pytest tests).

Expected results come from the independent reference implementation in
tests/el_oracle.py (EL+ completion rules + hitting-set tree), which itself is
cross-checked against ELK in test_oracle_agrees_with_elk.
"""

from __future__ import annotations

import json
import random
import re
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(HERE))

from el_oracle import all_justifications, classify  # noqa: E402
from random_ontology import random_ontology, write_ontology  # noqa: E402
from src.pipeline import Justifier  # noqa: E402
from src.staging import stage_ontology  # noqa: E402

N, AND, SOME = (lambda a: ('n', a)), (lambda *c: ('and', tuple(c))), (lambda r, c: ('some', r, c))


def run_and_compare(tmp_path, axioms, queries, classes=None, roles=None):
    classes = classes or sorted({m for ax in axioms for m in re.findall(r"'n', '([^']+)'", repr(ax))})
    roles = roles or sorted({r for ax in axioms for r in _roles(ax)})
    owl = tmp_path / 'o.owl'
    write_ontology(owl, classes, roles, axioms)
    j = Justifier(owl, tmp_path / 'work')
    for a, b in queries:
        expected = {frozenset(x) for x in all_justifications(axioms, a, b)}
        r = j.justify(a, b, timeout_ms=0)
        assert r.status in ('ok', 'not_entailed'), (a, b, r)
        assert {frozenset(x) for x in r.justifications} == expected, (a, b, r.justifications, expected)
    return j


def _roles(ax):
    if ax[0] == 'rsub':
        return [ax[1], ax[2]]
    if ax[0] == 'chain':
        return list(ax[1]) + [ax[2]]
    if ax[0] == 'trans':
        return [ax[1]]
    return re.findall(r"'some', '([^']+)'", repr(ax))


# ---------------------------------------------------------------------------
# regression tests: minimal ontologies on which the original code was wrong
# ---------------------------------------------------------------------------

def test_bundled_example(tmp_path):
    j = Justifier(ROOT / 'workspace' / 'test' / 'test.owl', tmp_path / 'work')
    r = j.justify('7', '6', timeout_ms=0)
    assert r.status == 'ok'
    assert [[j.original_axiom(i) for i in js] for js in r.justifications] == \
        [['EquivalentClasses(<7> ObjectIntersectionOf(<5> <6>))']]
    assert j.justify('7', '1').status == 'not_entailed'
    assert j.justify('7', '7').status == 'trivial'


def test_two_names_defined_as_the_same_existential(tmp_path):
    # original code: AssertionError in transform_class (assert last_id not in E)
    axioms = [('equiv', (N('A'), SOME('r', N('B')))), ('equiv', (N('C'), SOME('r', N('B'))))]
    run_and_compare(tmp_path, axioms, [('A', 'C'), ('C', 'A')])


def test_name_with_two_existential_definitions(tmp_path):
    # original code: the second definition overwrote the first (dicND2r_A) -> no justification
    axioms = [('equiv', (N('A5'), SOME('r0', N('A4')))),
              ('sub', N('A2'), SOME('r0', SOME('r0', N('A5')))),
              ('equiv', (N('A5'), SOME('r1', AND(N('A0'), N('A5'))))),
              ('sub', N('A5'), N('A4'))]
    run_and_compare(tmp_path, axioms, [('A2', 'A4'), ('A2', 'A5')])


def test_path_through_normalization_axioms_only(tmp_path):
    # original code: a path using only normalization axioms was dropped (mapback), so
    # the justification {0, 2} was reported as the non-minimal {0, 1, 2}
    axioms = [('equiv', (N('A0'), SOME('r1', AND(N('A1'), N('A0'), N('A4'))))),
              ('sub', N('A0'), AND(N('A0'), N('A4'))),
              ('equiv', (N('A1'), SOME('r1', N('A4'))))]
    run_and_compare(tmp_path, axioms, [('A0', 'A1')])


def test_reused_definition_is_not_free(tmp_path):
    # original code: nested (A4 ⊓ A0) was replaced by A3 (defined as A4 ⊓ A0) and the
    # definition then counted as free -> a set NOT entailing A1 ⊑ A4 was reported
    axioms = [('equiv', (N('A3'), AND(SOME('r0', N('A4')), N('A1')))),
              ('equiv', (N('A5'), SOME('r0', AND(N('A4'), N('A0'))))),
              ('equiv', (N('A3'), AND(N('A4'), N('A0')))),
              ('sub', N('A1'), N('A5'))]
    run_and_compare(tmp_path, axioms, [('A1', 'A4'), ('A1', 'A3')])


def test_role_hierarchy_and_chains(tmp_path):
    axioms = [('sub', N('A'), SOME('r', N('B'))), ('sub', N('B'), SOME('s', N('C'))),
              ('chain', ('r', 's'), 't'), ('equiv', (N('D'), SOME('t', N('C')))),
              ('rsub', 'r', 'u'), ('equiv', (N('E'), SOME('u', N('B')))),
              ('sub', N('A'), SOME('t', N('C'))), ('chain', ('t', 't'), 't')]
    run_and_compare(tmp_path, axioms, [('A', 'D'), ('A', 'E')])


# ---------------------------------------------------------------------------
# staging (EL++ input)
# ---------------------------------------------------------------------------

EL_PLUS_PLUS = """
Prefix(:=<http://example.org/o#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
# a comment
Ontology(<http://example.org/o>
Declaration(Class(:Heart))
Declaration(Class(:Organ))
Declaration(Class(:Valve))
Declaration(Class(:BodyPart))
Declaration(Class(:Thing2))
Declaration(Class(:Pump))
Declaration(ObjectProperty(:partOf))
Declaration(ObjectProperty(:hasPart))
Declaration(ObjectProperty(:locatedIn))
Declaration(ObjectProperty(:inside))
AnnotationAssertion(rdfs:label :Heart "heart")
SubClassOf(Annotation(rdfs:comment "annotated") :Heart :Organ)
SubClassOf(:Heart ObjectSomeValuesFrom(:hasPart :Valve))
SubClassOf(ObjectIntersectionOf(:Organ ObjectSomeValuesFrom(:hasPart :Valve)) :Pump)
EquivalentClasses(:BodyPart :Thing2 ObjectSomeValuesFrom(:partOf owl:Thing))
EquivalentClasses(:Organ :Thing2)
TransitiveObjectProperty(:partOf)
EquivalentObjectProperties(:locatedIn :inside)
SubObjectPropertyOf(ObjectPropertyChain(:partOf :partOf :partOf) :partOf)
DisjointClasses(:Heart :Valve)
ObjectPropertyDomain(:hasPart :Organ)
SubClassOf(:Valve owl:Nothing)
SubClassOf(:Valve ObjectHasValue(:partOf :myHeart))
ClassAssertion(:Heart :myHeart)
)
"""


def test_staging_el_plus_plus(tmp_path):
    src = tmp_path / 'o.owl'
    src.write_text(EL_PLUS_PLUS)
    st = stage_ontology(src, tmp_path / 'staged.owl')
    texts = [o.text for o in st.originals]
    ignored = {o.text.split('(')[0] for o in st.ignored}
    assert ignored == {'EquivalentClasses', 'DisjointClasses', 'ObjectPropertyDomain', 'SubClassOf',
                       'ClassAssertion'}
    assert len(st.ignored) == 6        # owl:Thing, DisjointClasses, domain, owl:Nothing, ObjectHasValue, assertion
    assert not any('AnnotationAssertion' in t for t in texts)
    lines = [line for line, _ in st.staged]
    h, o, p = (st.class2staged['http://example.org/o#' + n] for n in ('Heart', 'Organ', 'Pump'))
    part = st.role2staged['http://example.org/o#partOf']
    assert f'SubClassOf(<{h}> <{o}>)' in lines                                  # annotation removed
    assert f'SubObjectPropertyOf(ObjectPropertyChain(<{part}> <{part}>) <{part}>)' in lines  # transitivity
    assert any(l.startswith('EquivalentClasses(<X') for l in lines)             # GCI -> fresh name
    assert f'SubObjectPropertyOf(ObjectPropertyChain(<Q1> <{part}>) <{part}>)' in lines     # chain of 3
    assert sum(1 for l in lines if l.startswith('SubObjectPropertyOf(<')) == 2   # equivalent roles
    # role inclusions and chains are written after the class axioms
    kinds = [0 if not l.startswith('SubObjectPropertyOf') else (2 if 'Chain' in l else 1) for l in lines]
    assert kinds == sorted(kinds)
    assert st.resolve_class(':Heart') == h
    assert st.resolve_class('Heart') == h
    assert st.resolve_class('<http://example.org/o#Pump>') == p
    assert st.resolve_class('Nope') is None


def test_el_plus_plus_end_to_end(tmp_path):
    src = tmp_path / 'o.owl'
    src.write_text(EL_PLUS_PLUS)
    j = Justifier(src, tmp_path / 'work')
    r = j.justify('Heart', 'Pump', timeout_ms=0)
    assert r.status == 'ok'
    got = [sorted(j.original_axiom(i) for i in js) for js in r.justifications]
    assert got == [sorted([
        'SubClassOf(Annotation(rdfs:comment "annotated") :Heart :Organ)',
        'SubClassOf(:Heart ObjectSomeValuesFrom(:hasPart :Valve))',
        'SubClassOf(ObjectIntersectionOf(:Organ ObjectSomeValuesFrom(:hasPart :Valve)) :Pump)'])]
    # Organ ≡ Thing2: two-name equivalence
    r = j.justify('Thing2', 'Organ', timeout_ms=0)
    assert [[j.original_axiom(i) for i in js] for js in r.justifications] == [['EquivalentClasses(:Organ :Thing2)']]


STAGING_REGRESSIONS = """Prefix(:=<http://ex.org/o#>)
Ontology(<http://ex.org/o>
SubClassOf(:A ObjectSomeValuesFrom(:p :B))
SubClassOf(:B ObjectSomeValuesFrom(:p :C))
SubClassOf(ObjectSomeValuesFrom(:p :C) :D)
TransitiveObjectProperty(:p)
SubObjectPropertyOf(ObjectPropertyChain(:p :p) :p)
SubClassOf(:K :L)#old: SubClassOf(:K :Z)
HasKey(:A (:p) ())
SubClassOf(:B :E)
SubClassOf(<http://ex.org/o#B> <http://ex.org/o#E>)
EquivalentClasses(:E :F)
EquivalentClasses(:F :E)
SubClassOf(:A :Pun)
SubObjectPropertyOf(:Pun :p)
SubClassOf(:Pun :Q)
Import(<http://ex.org/other>)
)
"""


def _texts(j, r):
    return sorted(sorted(j.original_axiom(i) for i in js) for js in r.justifications)


def test_staging_regressions(tmp_path):
    src = tmp_path / 'o.owl'
    src.write_text(STAGING_REGRESSIONS)
    j = Justifier(src, tmp_path / 'work')
    # TransitiveObjectProperty(:p) and p o p -> p stage to the same chain: both are justifications
    r = j.justify('A', 'D', timeout_ms=0)
    base = ['SubClassOf(:A ObjectSomeValuesFrom(:p :B))', 'SubClassOf(:B ObjectSomeValuesFrom(:p :C))',
            'SubClassOf(ObjectSomeValuesFrom(:p :C) :D)']
    assert _texts(j, r) == sorted([sorted(base + ['SubObjectPropertyOf(ObjectPropertyChain(:p :p) :p)']),
                                   sorted(base + ['TransitiveObjectProperty(:p)'])])
    # '#' right after ')' starts a comment
    assert j.justify('K', 'Z').status == 'error'
    # HasKey (bare parenthesised lists) is read and ignored
    assert [o.text for o in j.staged.ignored] == ['HasKey(:A (:p) ())']
    # structurally equal axioms (other spelling / operand order) count once
    r = j.justify('B', 'F', timeout_ms=0)
    assert _texts(j, r) == [['EquivalentClasses(:E :F)', 'SubClassOf(:B :E)']]
    # punning: :Pun is a class and an object property
    r = j.justify(':A', ':Q', timeout_ms=0)
    assert _texts(j, r) == [['SubClassOf(:A :Pun)', 'SubClassOf(:Pun :Q)']]
    # owl:Thing / owl:Nothing
    assert j.justify('A', 'owl:Thing').status == 'trivial'
    assert j.justify('owl:Nothing', 'A').status == 'trivial'
    assert j.justify('A', 'owl:Nothing').status == 'not_entailed'
    assert j.staged.imports == ['http://ex.org/other']


def test_resolution_strategy_regression(tmp_path):
    # found by fuzzing: the THRESHOLD strategy of the SAT tool never finds the one
    # justification of A1 ⊑ A0 (r1 o r1 o r0 -> r1, r0 <-> r1, cyclic definitions)
    src = tmp_path / 'o.owl'
    src.write_text("""Ontology(
EquivalentClasses(<A3> ObjectIntersectionOf(<A5> ObjectSomeValuesFrom(<r1> <A1>) <A4>))
EquivalentClasses(<A2> ObjectSomeValuesFrom(<r1> ObjectSomeValuesFrom(<r0> <A2>)))
EquivalentClasses(<A0> ObjectSomeValuesFrom(<r0> ObjectSomeValuesFrom(<r1> <A3>)))
SubClassOf(<A2> ObjectSomeValuesFrom(<r1> ObjectIntersectionOf(<A1> <A4>)))
SubObjectPropertyOf(ObjectPropertyChain(<r1> <r1> <r0>) <r1>)
EquivalentClasses(<A1> ObjectSomeValuesFrom(<r1> <A2>))
SubClassOf(<A4> ObjectSomeValuesFrom(<r1> <A0>))
SubObjectPropertyOf(<r1> <r0>)
SubObjectPropertyOf(<r0> <r1>)
)
""")
    j = Justifier(src, tmp_path / 'work')
    r = j.justify('A1', 'A0', timeout_ms=20000)
    assert r.status == 'ok' and r.justifications == [[0, 2, 3, 4, 5, 6, 7]]


def test_chains_sharing_first_role_and_head(tmp_path):
    # found by fuzzing, shrunk to 9 axioms: r1 o r2 -> r1 and r1 o r0 -> r1 share (t, r).
    # just_object_chain accumulated the role paths of one chain into the next, so
    # A5 ⊑ A3 lost the justification that does not use r2 ⊑ r0.
    N, SOME = (lambda a: ('n', a)), (lambda r, c: ('some', r, c))
    axioms = [('equiv', (N('A3'), SOME('r0', SOME('r1', N('A4'))))),
              ('rsub', 'r2', 'r0'),
              ('equiv', (N('A5'), SOME('r1', SOME('r2', N('A1'))))),
              ('rsub', 'r0', 'r1'),
              ('sub', N('A1'), SOME('r0', SOME('r0', N('A0')))),
              ('sub', N('A0'), N('A4')),
              ('chain', ('r1', 'r2'), 'r1'),
              ('chain', ('r1', 'r1'), 'r0'),
              ('chain', ('r1', 'r0'), 'r1')]
    run_and_compare(tmp_path, axioms, [('A5', 'A3')])


def test_equivalent_roles_and_chains(tmp_path):
    # found by fuzzing, shrunk to 8 axioms: r0 ⊑ r2 ⊑ r1 ⊑ r0 (equivalent roles) plus
    # chains. ELK 0.4.3 misses A5 ⊑ A2 on this input; minH now gives ELK one role per
    # cycle of role inclusions (src/tools.py collapse_role_cycles).
    N, SOME, AND = (lambda a: ('n', a)), (lambda r, c: ('some', r, c)), (lambda *c: ('and', c))
    axioms = [('sub', N('A5'), SOME('r1', AND(N('A3'), N('A5')))),
              ('rsub', 'r2', 'r1'), ('rsub', 'r1', 'r0'), ('rsub', 'r0', 'r2'),
              ('chain', ('r2', 'r1'), 'r1'),
              ('equiv', (N('A2'), SOME('r0', AND(N('A0'), N('A3'))))),
              ('equiv', (N('A3'), AND(SOME('r0', N('A2')), N('A2')))),
              ('chain', ('r1', 'r2'), 'r2')]
    run_and_compare(tmp_path, axioms, [('A5', 'A2'), ('A5', 'A3'), ('A3', 'A2')])


def test_deep_role_cycle(tmp_path):
    # Staging creates a directed cycle. Computing its closure used to overflow
    # the Python stack before ELK could classify even this three-axiom input.
    roles = ' '.join(f'<r{i}>' for i in range(1000))
    src = tmp_path / 'o.owl'
    src.write_text(f"""Ontology(
SubClassOf(<A> ObjectSomeValuesFrom(<r0> <A>))
EquivalentObjectProperties({roles})
SubClassOf(ObjectSomeValuesFrom(<r999> <A>) <B>)
)""")
    j = Justifier(src, tmp_path / 'work')
    assert j.justify('A', 'B').justifications == [[0, 1, 2]]


def test_deep_role_chain(tmp_path):
    # The self-loop witnesses every prefix. Both the ELK taxonomy and the
    # nested H-rule premises for the fresh prefix roles can be 1000 deep.
    axioms = [('sub', N('A'), SOME('r', N('A'))),
              ('chain', ('r',) * 1000, 't'),
              ('sub', SOME('t', N('A')), N('B'))]
    run_and_compare(tmp_path, axioms, [('A', 'B'), ('B', 'A')])


def test_linked_role_cycles_and_nonregular_chains(tmp_path):
    # a and b are equivalent, as are c and d. The path b -> e -> c is
    # one-way. The second chain puts a super-role of its head in the middle.
    axioms = [('sub', N('A'), SOME('a', N('B'))), ('sub', N('B'), SOME('b', N('C'))),
              ('sub', N('C'), SOME('a', N('D'))), ('sub', N('D'), SOME('b', N('E'))),
              ('sub', SOME('d', N('E')), N('Z')),
              ('rsub', 'a', 'b'), ('rsub', 'b', 'a'), ('rsub', 'c', 'd'), ('rsub', 'd', 'c'),
              ('rsub', 'b', 'e'), ('rsub', 'e', 'c'),
              ('chain', ('b', 'd', 'a', 'b'), 'c'), ('chain', ('a', 'd', 'a'), 'b'),
              ('trans', 'd'), ('chain', ('d', 'd'), 'd')]
    run_and_compare(tmp_path, axioms, [(a, 'Z') for a in 'ABCDE'])


def test_equivalent_role_origins_and_unsupported_inverses(tmp_path):
    src = tmp_path / 'o.owl'
    src.write_text("""Ontology(
SubClassOf(<A> ObjectSomeValuesFrom(<r> <B>))
SubClassOf(ObjectSomeValuesFrom(<t> <B>) <Z>)
EquivalentObjectProperties(<r> <s> <t>)
SubObjectPropertyOf(<r> <s>)
SubObjectPropertyOf(ObjectPropertyChain(<s>) <t>)
InverseObjectProperties(<r> <t>)
SubObjectPropertyOf(ObjectInverseOf(<r>) <t>)
SubObjectPropertyOf(ObjectPropertyChain(<r> ObjectInverseOf(<s>)) <t>)
TransitiveObjectProperty(ObjectInverseOf(<r>))
)""")
    j = Justifier(src, tmp_path / 'work')
    assert [o.index for o in j.staged.ignored] == [5, 6, 7, 8]
    # Either the n-ary equivalence alone or both inclusions supply the path.
    assert j.justify('A', 'Z').justifications == [[0, 1, 2], [0, 1, 3, 4]]


def test_overlapping_role_equivalences(tmp_path, monkeypatch):
    from src import staging

    # Each of the 12 edges can come from either equivalence. There are only
    # two minimal answers. Catch the exponential expansion at a safe size.
    roles = ' '.join(f'<r{i}>' for i in range(13))
    src = tmp_path / 'o.owl'
    src.write_text(f"""Ontology(
SubClassOf(<A> ObjectSomeValuesFrom(<r0> <A>))
SubClassOf(ObjectSomeValuesFrom(<r12> <A>) <B>)
EquivalentObjectProperties({roles})
EquivalentObjectProperties({roles} <s>)
)""")
    minimize = staging.minimal_sets

    def check_candidates(sets):
        candidates = list(sets)
        assert len(candidates) < 2 ** 12
        return minimize(candidates)

    monkeypatch.setattr(staging, 'minimal_sets', check_candidates)
    j = Justifier(src, tmp_path / 'work')
    assert j.justify('A', 'B').justifications == [[0, 1, 2], [0, 1, 3]]


def test_cli(tmp_path):
    out = tmp_path / 'out'
    proc = subprocess.run([sys.executable, str(ROOT / 'justify.py'), '--ontology',
                           str(ROOT / 'workspace' / 'test' / 'test.owl'), '-s', '7 6', '-s', '<7> <5>',
                           '-s', '7 1', '--output-dir', str(out), '--json'],
                          capture_output=True, text=True, timeout=600)
    assert proc.returncode == 0, proc.stderr
    data = json.loads(proc.stdout)
    assert [q['status'] for q in data['queries']] == ['ok', 'ok', 'not_entailed']
    assert data['queries'][1]['justifications'] == [['EquivalentClasses(<7> ObjectIntersectionOf(<5> <6>))']]
    assert (out / 'justifications.txt').exists()
    assert not (out / 'work').exists()


# ---------------------------------------------------------------------------
# differential tests on random ontologies
# ---------------------------------------------------------------------------

@pytest.mark.parametrize('profile,seed', [(p, s) for p in ('el', 'el_plus', 'full') for s in range(4)])
def test_random_ontologies(tmp_path, profile, seed):
    rng = random.Random(10_000 + seed)
    classes, roles, axioms = random_ontology(rng, 6, 3, 10, profile)
    sub = classify(axioms)
    queries = [(a, b) for a in classes for b in classes if a != b and b in sub.get(a, ())][:6]
    queries.append(('A0', 'A1'))
    run_and_compare(tmp_path, axioms, queries, classes, roles)


def test_oracle_agrees_with_elk(tmp_path):
    """The oracle's classification equals ELK's on random EL+ ontologies."""
    elk = ROOT / 'pakages' / 'elk-tools' / 'elk-standalone.jar'
    for seed in range(5):
        classes, roles, axioms = random_ontology(random.Random(seed), 6, 3, 10, 'full')
        write_ontology(tmp_path / 'o.owl', classes, roles, axioms)
        subprocess.run(['java', '-jar', str(elk), '-i', str(tmp_path / 'o.owl'), '-c', '-o',
                        str(tmp_path / 'o.tax')], check=True, capture_output=True)
        sup = {c: {c} for c in classes}
        for line in (tmp_path / 'o.tax').read_text().splitlines():
            names = [n for n in re.findall(r'<([^>]*)>', line) if n in sup]
            if line.startswith('SubClassOf') and len(names) == 2:
                sup[names[0]].add(names[1])
            elif line.startswith('EquivalentClasses'):
                for a in names:
                    sup[a].update(names)
        changed = True
        while changed:
            changed = False
            for a in classes:
                new = set().union(*(sup[b] for b in sup[a]))
                if not new <= sup[a]:
                    sup[a] |= new
                    changed = True
        mine = classify(axioms)
        assert {c: mine.get(c, {c}) & set(classes) for c in classes} == sup
