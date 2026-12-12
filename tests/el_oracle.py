"""Independent reference implementation used only by the tests.

* a small EL+ reasoner (completion rules of Baader, Brandt & Lutz 2005 / CEL)
  over concept names, conjunction, existential restriction, role inclusions
  and role chains of any length;
* Reiter's hitting-set tree (HST) to enumerate *all* justifications of a
  subsumption A ⊑ B with that reasoner as the entailment oracle.

Nothing here shares code with minH, so it can be used to cross-check minH's
results.

Concept expressions:  ('n', name) | ('and', (c1, c2, ...)) | ('some', role, c)
Axioms:               ('sub', C, D) | ('equiv', (C1, ..., Cn))
                      ('rsub', r, s) | ('chain', (r1, ..., rn), t) | ('trans', r)
"""

from __future__ import annotations

import itertools


# ---------------------------------------------------------------------------
# normalization (structural transformation, conservative extension)
# ---------------------------------------------------------------------------

class _Normalizer:
    def __init__(self):
        self.fresh = 0
        self.conj = []    # (frozenset(A1..An), B)       A1 ⊓ ... ⊓ An ⊑ B
        self.ex_r = []    # (A, r, B)                    A ⊑ ∃r.B
        self.ex_l = []    # (r, A, B)                    ∃r.A ⊑ B
        self.rsub = []    # (r, s)
        self.chain = []   # (r, s, t)
        self.names = set()

    def new(self, prefix='_X'):
        self.fresh += 1
        return f'{prefix}{self.fresh}'

    # name X with C ⊑ X   (C occurs negatively)
    def neg(self, c):
        if c[0] == 'n':
            self.names.add(c[1])
            return c[1]
        x = self.new()
        self.names.add(x)
        if c[0] == 'and':
            self.conj.append((frozenset(self.neg(d) for d in c[1]), x))
        else:
            self.ex_l.append((c[1], self.neg(c[2]), x))
        return x

    # name X with X ⊑ C   (C occurs positively)
    def pos(self, c):
        if c[0] == 'n':
            self.names.add(c[1])
            return c[1]
        x = self.new()
        self.names.add(x)
        self.sub(('n', x), c)
        return x

    def sub(self, c, d):
        if d[0] == 'and':
            for di in d[1]:
                self.sub(c, di)
            return
        a = self.neg(c)
        if d[0] == 'n':
            self.names.add(d[1])
            self.conj.append((frozenset([a]), d[1]))
        else:
            self.ex_r.append((a, d[1], self.pos(d[2])))

    def axiom(self, ax):
        kind = ax[0]
        if kind == 'sub':
            self.sub(ax[1], ax[2])
        elif kind == 'equiv':
            for c, d in itertools.permutations(ax[1], 2):
                self.sub(c, d)
        elif kind == 'rsub':
            self.rsub.append((ax[1], ax[2]))
        elif kind == 'trans':
            self.chain.append((ax[1], ax[1], ax[1]))
        elif kind == 'chain':
            roles, t = list(ax[1]), ax[2]
            if len(roles) == 1:
                self.rsub.append((roles[0], t))
                return
            while len(roles) > 2:
                u = self.new('_R')
                self.chain.append((roles[0], roles[1], u))
                roles = [u] + roles[2:]
            self.chain.append((roles[0], roles[1], t))
        else:
            raise ValueError(ax)


def classify(axioms):
    """Return {A: set of subsumers} for all concept names (incl. fresh ones)."""
    nz = _Normalizer()
    for ax in axioms:
        nz.axiom(ax)

    S = {a: {a} for a in nz.names}
    R = {}  # role -> set of (X, Y)

    sup_roles = {}
    for r, s in nz.rsub:
        sup_roles.setdefault(r, set()).add(s)

    def add_edge(r, x, y, queue):
        pairs = R.setdefault(r, set())
        if (x, y) not in pairs:
            pairs.add((x, y))
            queue.append(('R', r, x, y))

    queue = [('S', a, a) for a in S]
    while queue:
        item = queue.pop()
        if item[0] == 'S':
            _, x, a = item
            for lhs, b in nz.conj:
                if a in lhs and lhs <= S[x] and b not in S[x]:
                    S[x].add(b)
                    queue.append(('S', x, b))
            for a2, r, b in nz.ex_r:
                if a2 == a:
                    add_edge(r, x, b, queue)
            # x as a successor: (w, x) in R[r], a in S[x], ∃r.a ⊑ b
            for r, a2, b in nz.ex_l:
                if a2 == a:
                    for (w, y) in list(R.get(r, ())):
                        if y == x and b not in S[w]:
                            S[w].add(b)
                            queue.append(('S', w, b))
        else:
            _, r, x, y = item
            for r2, a, b in nz.ex_l:
                if r2 == r and a in S[y] and b not in S[x]:
                    S[x].add(b)
                    queue.append(('S', x, b))
            for s in sup_roles.get(r, ()):
                add_edge(s, x, y, queue)
            for r1, s1, t in nz.chain:
                if r1 == r:
                    for (y2, z) in list(R.get(s1, ())):
                        if y2 == y:
                            add_edge(t, x, z, queue)
                if s1 == r:
                    for (w, x2) in list(R.get(r1, ())):
                        if x2 == x:
                            add_edge(t, w, y, queue)
    return S


def entails(axioms, a, b):
    if a == b:
        return True
    s = classify(axioms)
    return a in s and b in s[a]


# ---------------------------------------------------------------------------
# all justifications (Reiter's hitting-set tree)
# ---------------------------------------------------------------------------

def _one_justification(axioms, ids, a, b):
    """Shrink `ids` (which must entail a ⊑ b) to one minimal subset."""
    current = list(ids)
    i = 0
    while i < len(current):
        trial = current[:i] + current[i + 1:]
        if entails([axioms[j] for j in trial], a, b):
            current = trial
        else:
            i += 1
    return frozenset(current)


def all_justifications(axioms, a, b, max_nodes=200000):
    """All minimal subsets (as frozensets of indexes into `axioms`) that entail a ⊑ b."""
    universe = frozenset(range(len(axioms)))
    if a == b:
        return {frozenset()}
    if not entails(axioms, a, b):
        return set()
    found = set()
    seen_paths = set()
    stack = [frozenset()]
    nodes = 0
    while stack:
        removed = stack.pop()
        if removed in seen_paths:
            continue
        seen_paths.add(removed)
        nodes += 1
        if nodes > max_nodes:
            raise RuntimeError('HST too large')
        rest = universe - removed
        # reuse a known justification disjoint from the path (Reiter's reuse)
        just = next((j for j in found if not (j & removed)), None)
        if just is None:
            if not entails([axioms[i] for i in sorted(rest)], a, b):
                continue
            just = _one_justification(axioms, sorted(rest), a, b)
            found.add(just)
        for ax in just:
            stack.append(removed | {ax})
    return found
