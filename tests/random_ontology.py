"""Random EL+ ontologies for differential testing (see tests/el_oracle.py)."""

from __future__ import annotations

import random

PROFILES = {
    # what the minH core was designed for: named left-hand sides
    'el': dict(sub_nn=3, sub_nc=3, equiv_nc=4, equiv_nn=0, gci=0, rsub=0, chain=0, trans=0, chain3=0),
    'el_plus': dict(sub_nn=3, sub_nc=3, equiv_nc=4, equiv_nn=0, gci=0, rsub=2, chain=2, trans=0, chain3=0),
    # everything the staging step rewrites as well
    # trans gives TransitiveObjectProperty(r), chain_rr the (different) axiom r o r -> r
    'full': dict(sub_nn=3, sub_nc=3, equiv_nc=4, equiv_nn=1, gci=2, rsub=2, chain=2, trans=1, chain3=1,
                 chain_rr=1),
    # full, plus a cycle of role inclusions (equivalent roles), as in tests/test_minh.py
    'cyclic': dict(sub_nn=3, sub_nc=3, equiv_nc=4, equiv_nn=1, gci=2, rsub=0, chain=3, trans=1, chain3=1,
                   chain_rr=1),
}


def random_ontology(rng: random.Random, n_classes=6, n_roles=2, n_axioms=8, profile='el', depth=2,
                    only_regular=False):
    classes = [f'A{i}' for i in range(n_classes)]
    roles = [f'r{i}' for i in range(n_roles)]
    weights = PROFILES[profile]
    kinds = [k for k in weights for _ in range(weights[k])]

    def concept(d):
        if d == 0 or rng.random() < 0.35:
            return ('n', rng.choice(classes))
        if rng.random() < 0.5:
            return ('some', rng.choice(roles), concept(d - 1))
        k = rng.choice([2, 2, 3])
        conj = []
        for _ in range(k):
            c = concept(d - 1)
            if c[0] == 'and':
                conj.extend(x for x in c[1] if x not in conj)
            elif c not in conj:
                conj.append(c)
        return conj[0] if len(conj) == 1 else ('and', tuple(conj))

    def complex_concept():
        for _ in range(100):
            c = concept(depth)
            if c[0] != 'n':
                return c
        return ('some', roles[0], ('n', classes[0]))

    axioms, texts = [], set()
    attempts = 0
    while len(axioms) < n_axioms and attempts < 1000:
        attempts += 1
        kind = rng.choice(kinds)
        a, b = rng.sample(classes, 2)
        if kind == 'sub_nn':
            ax = ('sub', ('n', a), ('n', b))
        elif kind == 'sub_nc':
            ax = ('sub', ('n', a), complex_concept())
        elif kind == 'equiv_nc':
            ax = ('equiv', (('n', a), complex_concept()))
        elif kind == 'equiv_nn':
            ax = ('equiv', (('n', a), ('n', b)))
        elif kind == 'gci':
            ax = ('sub', complex_concept(), ('n', b))
        elif kind == 'rsub':
            if len(roles) < 2:
                continue
            r, s = rng.sample(roles, 2)
            ax = ('rsub', r, s)
        elif kind == 'chain':
            ax = ('chain', (rng.choice(roles), rng.choice(roles)), rng.choice(roles))
        elif kind == 'chain3':
            ax = ('chain', tuple(rng.choice(roles) for _ in range(3)), rng.choice(roles))
        elif kind == 'trans':
            ax = ('trans', rng.choice(roles))
        elif kind == 'chain_rr':
            r = rng.choice(roles)
            ax = ('chain', (r, r), r)
        else:
            raise ValueError(kind)
        if only_regular and not regular(ax, roles):
            continue
        key = axiom_key(ax)
        if key in texts:
            continue
        texts.add(key)
        axioms.append(ax)
    if profile == 'cyclic' and len(roles) >= 2:
        k = rng.choice(range(2, len(roles) + 1))
        axioms += [('rsub', roles[i], roles[(i + 1) % k]) for i in range(k)]
    return classes, roles, axioms


def regular(ax, roles):
    """Regular role hierarchy (OWL 2 global restriction; optional, minH does not need it): with
    the order r0 < r1 < ..., role inclusions go upwards and a chain S1..Sn -> R uses
    roles below R, except R itself as first or last role (R R -> R is transitivity)."""
    rank = {r: i for i, r in enumerate(roles)}
    if ax[0] == 'rsub':
        return rank[ax[1]] < rank[ax[2]]
    if ax[0] == 'chain':
        chain, t = list(ax[1]), ax[2]
        if len(chain) == 2 and chain[0] == chain[1] == t:
            return True
        if chain[0] == t:
            chain = chain[1:]
        elif chain[-1] == t:
            chain = chain[:-1]
        return all(rank[r] < rank[t] for r in chain)
    return True


def concept_key(c):
    if c[0] == 'n':
        return c[1]
    if c[0] == 'and':
        return frozenset(concept_key(d) for d in c[1])
    return ('some', c[1], concept_key(c[2]))


def axiom_key(ax):
    """OWL structural equality (operands of EquivalentClasses / ObjectIntersectionOf
    are sets), as applied by the staging step and the OWL API."""
    if ax[0] == 'sub':
        return ('sub', concept_key(ax[1]), concept_key(ax[2]))
    if ax[0] == 'equiv':
        return ('equiv', frozenset(concept_key(c) for c in ax[1]))
    return ax


def render(c):
    if c[0] == 'n':
        return f'<{c[1]}>'
    if c[0] == 'and':
        return 'ObjectIntersectionOf(' + ' '.join(render(d) for d in c[1]) + ')'
    return f'ObjectSomeValuesFrom(<{c[1]}> {render(c[2])})'


def to_functional(ax):
    if ax[0] == 'sub':
        return f'SubClassOf({render(ax[1])} {render(ax[2])})'
    if ax[0] == 'equiv':
        return 'EquivalentClasses(' + ' '.join(render(c) for c in ax[1]) + ')'
    if ax[0] == 'rsub':
        return f'SubObjectPropertyOf(<{ax[1]}> <{ax[2]}>)'
    if ax[0] == 'trans':
        return f'TransitiveObjectProperty(<{ax[1]}>)'
    if ax[0] == 'chain':
        roles = ax[1]
        return ('SubObjectPropertyOf(ObjectPropertyChain(' + ' '.join(f'<{r}>' for r in roles)
                + f') <{ax[2]}>)')
    raise ValueError(ax)


def write_ontology(path, classes, roles, axioms):
    lines = ['Prefix(owl:=<http://www.w3.org/2002/07/owl#>)', '', 'Ontology(']
    lines += [f'Declaration(Class(<{c}>))' for c in classes]
    lines += [f'Declaration(ObjectProperty(<{r}>))' for r in roles]
    lines += [to_functional(ax) for ax in axioms]
    lines.append(')')
    with open(path, 'w') as f:
        f.write('\n'.join(lines) + '\n')
