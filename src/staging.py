"""Stage an OWL 2 EL (EL++) ontology in functional-style syntax for minH.

The core of minH (``src/normalize_given_ontology_NoEdgeForRole.py``) reads a
very restricted line format: one axiom per line, every entity written as
``<name>`` and declared, only SubClassOf / EquivalentClasses over names,
ObjectIntersectionOf and ObjectSomeValuesFrom, SubObjectPropertyOf and binary
ObjectPropertyChain. It also uses substring tests on each line (e.g. a line
containing "Annotation" or "Chain" is treated specially), so IRIs are not safe
to pass through.

This module parses an arbitrary functional-syntax document and writes a
*staged* copy in that format:

* every class is renamed to ``<C{i}>`` and every object property to
  ``<R{i}>`` (fresh helper names are ``<X{i}>`` / ``<Q{i}>``);
* EL++ axioms are rewritten into the EL+ fragment handled by the core where
  this is an equivalence-preserving (or conservative) rewriting:

  - ``EquivalentClasses(C1 ... Cn)``  ->  binary equivalences
    (a class name is moved to the left; two complex operands get a fresh
    name);
  - ``SubClassOf(C D)`` with a complex ``C``  ->  ``X ≡ C, X ⊑ D``
    (``X`` fresh);
  - ``TransitiveObjectProperty(r)``  ->  ``r ∘ r ⊑ r``;
  - ``EquivalentObjectProperties(r1 ... rn)``  ->  role inclusions;
  - ``SubObjectPropertyOf(ObjectPropertyChain(r1 ... rn) t)`` with ``n > 2``
    -> binary chains over fresh roles; ``n = 1`` -> a role inclusion;
  - nested ``ObjectIntersectionOf`` is flattened, duplicate conjuncts removed;

* all other axioms (owl:Thing / owl:Nothing, DisjointClasses, nominals,
  ObjectHasValue / ObjectHasSelf, domain and range axioms, reflexive roles,
  data properties, assertions, ...) are not used for reasoning; they are
  listed in the report as *ignored*.

Every staged axiom remembers the indexes of the original axioms it comes from,
so the justifications computed on the staged ontology can be mapped back to
the original axioms (see :func:`map_justifications`).
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

OWL_NS = 'http://www.w3.org/2002/07/owl#'
TOP_BOTTOM = {'owl:Thing', 'owl:Nothing', OWL_NS + 'Thing', OWL_NS + 'Nothing',
              'owl:topObjectProperty', 'owl:bottomObjectProperty',
              OWL_NS + 'topObjectProperty', OWL_NS + 'bottomObjectProperty'}

NON_LOGICAL = {'Declaration', 'AnnotationAssertion', 'SubAnnotationPropertyOf',
               'AnnotationPropertyDomain', 'AnnotationPropertyRange', 'Import',
               'Annotation'}

_TOKEN = re.compile(r'\(|\)|<[^>]*>|"(?:[^"\\]|\\.)*"(?:\^\^(?:<[^>]*>|[^\s()]+)|@[\w-]+)?'
                    r'|[^\s()<>"]+')


_KEYWORD = re.compile(r'[A-Za-z][A-Za-z0-9]*')


class StagingError(ValueError):
    """The input cannot be read as an OWL functional-syntax ontology."""


class Unsupported(ValueError):
    """An axiom (or expression) outside the fragment handled by minH."""


# ---------------------------------------------------------------------------
# reading functional syntax
# ---------------------------------------------------------------------------

def _strip_comments(text: str) -> str:
    out, i, n = [], 0, len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif ch == '<':
            j = text.find('>', i)
            j = n - 1 if j < 0 else j
            out.append(text[i:j + 1])
            i = j + 1
        elif ch == '#':   # IRIs and literals are consumed above: any other '#' starts a comment
            j = text.find('\n', i)
            i = n if j < 0 else j
        else:
            out.append(ch)
            i += 1
    return ''.join(out)


def _parse_tokens(tokens, pos=0):
    """tokens -> list of trees; a tree is a str atom or (head, [children])."""
    items = []
    while pos < len(tokens):
        tok = tokens[pos]
        if tok == ')':
            return items, pos
        if tok == '(':    # anonymous group, e.g. the property lists of HasKey(:A (:r) ())
            children, pos = _parse_tokens(tokens, pos + 1)
            if pos >= len(tokens) or tokens[pos] != ')':
                raise StagingError('unbalanced parentheses')
            items.append(('', children))
            pos += 1
            continue
        # a constructor name is a bare keyword; IRIs (':A', '<..>') are never heads
        if pos + 1 < len(tokens) and tokens[pos + 1] == '(' and _KEYWORD.fullmatch(tok):
            children, pos = _parse_tokens(tokens, pos + 2)
            if pos >= len(tokens) or tokens[pos] != ')':
                raise StagingError(f'unbalanced parentheses in {tok}(...)')
            items.append((tok, children))
            pos += 1
        else:
            items.append(tok)
            pos += 1
    return items, pos


def _source_text(tree) -> str:
    if isinstance(tree, str):
        return tree
    head, children = tree
    return f'{head}(' + ' '.join(_source_text(c) for c in children) + ')'


@dataclass
class Document:
    prefixes: dict
    axioms: list          # trees of the ontology's axioms (incl. declarations)


def read_document(path: Path) -> Document:
    text = Path(path).read_text(encoding='utf-8-sig')
    stripped = text.lstrip()
    if stripped.startswith('<?xml') or stripped.startswith('<rdf') or stripped.startswith('@prefix') \
            or stripped.startswith('<Ontology'):
        raise StagingError(
            'the ontology must be in OWL functional-style syntax '
            '(e.g. save it from Protégé with "OWL Functional Syntax")')
    tokens = _TOKEN.findall(_strip_comments(text))
    trees, pos = _parse_tokens(tokens)
    if pos != len(tokens):
        raise StagingError('unbalanced parentheses')
    prefixes = {
        'owl:': OWL_NS,
        'rdf:': 'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
        'rdfs:': 'http://www.w3.org/2000/01/rdf-schema#',
        'xsd:': 'http://www.w3.org/2001/XMLSchema#',
    }
    ontology = None
    for tree in trees:
        if isinstance(tree, tuple) and tree[0] == 'Prefix':
            # Prefix(p:=<iri>) is tokenized as 'p:=<iri>' or 'p:=' '<iri>'
            joined = ''.join(c for c in tree[1] if isinstance(c, str))
            m = re.match(r'^([^=]*)=<([^>]*)>$', joined)
            if m:
                prefixes[m.group(1)] = m.group(2)
        elif isinstance(tree, tuple) and tree[0] == 'Ontology':
            if ontology is not None:
                raise StagingError('more than one Ontology(...) block')
            ontology = tree
    if ontology is None:
        raise StagingError('no Ontology(...) block found: is this OWL functional-style syntax?')
    axioms = [c for c in ontology[1] if isinstance(c, tuple)]
    return Document(prefixes, axioms)


def expand_iri(atom: str, prefixes: dict) -> str:
    """'<iri>' -> 'iri'; 'p:local' -> full IRI; other atoms are returned unchanged."""
    if atom.startswith('<') and atom.endswith('>'):
        return atom[1:-1]
    if ':' in atom and not atom.startswith('"'):
        p, local = atom.split(':', 1)
        if p + ':' in prefixes:
            return prefixes[p + ':'] + local
    return atom


# ---------------------------------------------------------------------------
# staging
# ---------------------------------------------------------------------------

@dataclass
class OriginalAxiom:
    index: int
    text: str
    status: str = 'used'          # used | ignored
    reason: str = ''


@dataclass
class StagedOntology:
    originals: list = field(default_factory=list)       # OriginalAxiom, logical axioms only
    staged: list = field(default_factory=list)          # (axiom line, tuple of original indexes)
    class2staged: dict = field(default_factory=dict)    # full IRI -> 'C{i}'
    role2staged: dict = field(default_factory=dict)     # full IRI -> 'R{i}'
    prefixes: dict = field(default_factory=dict)
    imports: list = field(default_factory=list)         # IRIs of Import(...): not followed

    # -- names -------------------------------------------------------------
    def staged_class(self, iri: str) -> str:
        if iri not in self.class2staged:
            self.class2staged[iri] = f'C{len(self.class2staged)}'
        return self.class2staged[iri]

    def staged_role(self, iri: str) -> str:
        if iri not in self.role2staged:
            self.role2staged[iri] = f'R{len(self.role2staged)}'
        return self.role2staged[iri]

    def resolve_class(self, name: str) -> str | None:
        """User-supplied class name (full IRI, <IRI>, prefixed name, or IRI
        fragment / local name) -> staged name, or None if unknown."""
        name = name.strip()
        iri = expand_iri(name, self.prefixes)
        if iri in self.class2staged:
            return self.class2staged[iri]
        local = [k for k in self.class2staged
                 if re.split(r'[#/]', k)[-1] == name.lstrip('#') or k == name]
        if len(local) == 1:
            return self.class2staged[local[0]]
        if len(local) > 1:
            raise ValueError(f'class name {name!r} is ambiguous: ' + ', '.join(sorted(local)))
        return None

    def write(self, path: Path) -> None:
        lines = ['Prefix(owl:=<http://www.w3.org/2002/07/owl#>)', '', 'Ontology(']
        used_c, used_r = set(), set()
        for line, _ in self.staged:
            for tok in re.findall(r'<([^>]*)>', line):
                (used_r if tok[0] in 'RQ' else used_c).add(tok)
        for c in sorted(used_c, key=lambda s: (s[0], int(s[1:]))):
            lines.append(f'Declaration(Class(<{c}>))')
        for r in sorted(used_r, key=lambda s: (s[0], int(s[1:]))):
            lines.append(f'Declaration(ObjectProperty(<{r}>))')
        lines.append('')
        lines += [line for line, _ in self.staged]
        lines.append(')')
        Path(path).write_text('\n'.join(lines) + '\n', encoding='utf-8')

    @property
    def ignored(self):
        return [o for o in self.originals if o.status == 'ignored']

    def chain_index(self, r: str, s: str, t: str) -> int:
        """Staged index of the role chain axiom r ∘ s ⊑ t (staged role names).
        Staged lines are distinct, so there is exactly one."""
        target = f'SubObjectPropertyOf(ObjectPropertyChain(<{r}> <{s}>) <{t}>)'
        for i, (line, _) in enumerate(self.staged):
            if line == target:
                return i
        raise KeyError(target)


class _Stager:
    def __init__(self, doc: Document):
        self.doc = doc
        self.out = StagedOntology(prefixes=doc.prefixes)
        self.fresh_c = 0
        self.fresh_r = 0
        self.classes, self.roles = set(), set()
        for ax in doc.axioms:
            if ax[0] == 'Declaration' and ax[1] and isinstance(ax[1][-1], tuple):
                kind, args = ax[1][-1]
                if kind == 'Class' and args:
                    self.classes.add(expand_iri(args[0], doc.prefixes))
                elif kind == 'ObjectProperty' and args:
                    self.roles.add(expand_iri(args[0], doc.prefixes))

    def fresh_class(self):
        self.fresh_c += 1
        return f'X{self.fresh_c}'

    def fresh_role(self):
        self.fresh_r += 1
        return f'Q{self.fresh_r}'

    # -- expressions ---------------------------------------------------------
    def name(self, atom, kind):
        if not isinstance(atom, str):
            raise Unsupported(f'complex {kind} expression {_source_text(atom)}')
        iri = expand_iri(atom, self.doc.prefixes)
        if iri in TOP_BOTTOM:
            raise Unsupported(f'{atom} (owl:Thing / owl:Nothing / top or bottom role) is not supported')
        if atom.startswith('"'):
            raise Unsupported('literal')
        # an IRI may be both a class and an object property (OWL 2 punning):
        # classes (C{i}) and roles (R{i}) are staged independently
        if kind == 'class':
            return self.out.staged_class(iri)
        return self.out.staged_role(iri)

    def concept(self, tree):
        """tree -> ('n', name) | ('and', tuple) | ('some', role, concept)"""
        if isinstance(tree, str):
            return ('n', self.name(tree, 'class'))
        head, args = tree
        if head == 'ObjectIntersectionOf':
            conj = []
            for a in args:
                c = self.concept(a)
                for d in (c[1] if c[0] == 'and' else (c,)):
                    if d not in conj:
                        conj.append(d)
            if not conj:
                raise Unsupported('empty ObjectIntersectionOf')
            return conj[0] if len(conj) == 1 else ('and', tuple(conj))
        if head == 'ObjectSomeValuesFrom':
            if len(args) != 2:
                raise Unsupported('malformed ObjectSomeValuesFrom')
            return ('some', self.name(args[0], 'role'), self.concept(args[1]))
        raise Unsupported(f'{head} is not supported (only class names, '
                          'ObjectIntersectionOf and ObjectSomeValuesFrom are)')

    @staticmethod
    def render(c) -> str:
        if c[0] == 'n':
            return f'<{c[1]}>'
        if c[0] == 'and':
            return 'ObjectIntersectionOf(' + ' '.join(_Stager.render(d) for d in c[1]) + ')'
        return f'ObjectSomeValuesFrom(<{c[1]}> {_Stager.render(c[2])})'

    # -- axioms --------------------------------------------------------------
    def stage(self, tree):
        """Return the staged axiom lines of one original axiom (may raise Unsupported)."""
        head, args = tree
        args = [a for a in args if not (isinstance(a, tuple) and a[0] == 'Annotation')]
        r = self.render
        if head == 'SubClassOf':
            if len(args) != 2:
                raise Unsupported('malformed SubClassOf')
            c, d = self.concept(args[0]), self.concept(args[1])
            if c == d or (c[0] == 'n' and d[0] == 'and' and c in d[1] and len(d[1]) == 1):
                return []  # tautology
            if c[0] == 'n':
                return [f'SubClassOf({r(c)} {r(d)})']
            x = ('n', self.fresh_class())
            return [f'EquivalentClasses({r(x)} {r(c)})', f'SubClassOf({r(x)} {r(d)})']
        if head == 'EquivalentClasses':
            ops = []
            for a in args:
                c = self.concept(a)
                if c not in ops:
                    ops.append(c)
            if len(ops) < 2:
                return []
            names = [c for c in ops if c[0] == 'n']
            if names:
                pivot = names[0]
            else:
                pivot = ('n', self.fresh_class())
            return [f'EquivalentClasses({r(pivot)} {r(c)})' for c in ops if c != pivot]
        if head == 'SubObjectPropertyOf':
            if len(args) != 2:
                raise Unsupported('malformed SubObjectPropertyOf')
            t = self.name(args[1], 'role')
            sub = args[0]
            if isinstance(sub, tuple) and sub[0] == 'ObjectPropertyChain':
                chain = [self.name(a, 'role') for a in sub[1]]
                return self.chain(chain, t)
            s = self.name(sub, 'role')
            return [] if s == t else [f'SubObjectPropertyOf(<{s}> <{t}>)']
        if head == 'EquivalentObjectProperties':
            roles = []
            for a in args:
                n = self.name(a, 'role')
                if n not in roles:
                    roles.append(n)
            if len(roles) < 2:
                return []
            return [f'SubObjectPropertyOf(<{a}> <{b}>)'
                    for a, b in zip(roles, roles[1:] + roles[:1])]
        if head == 'TransitiveObjectProperty':
            if len(args) != 1:
                raise Unsupported('malformed TransitiveObjectProperty')
            n = self.name(args[0], 'role')
            return [f'SubObjectPropertyOf(ObjectPropertyChain(<{n}> <{n}>) <{n}>)']
        raise Unsupported(f'{head} axioms are not supported')

    _SYMMETRIC = {'EquivalentClasses', 'EquivalentObjectProperties', 'DisjointClasses',
                  'ObjectIntersectionOf', 'ObjectUnionOf', 'DisjointObjectProperties',
                  'EquivalentDataProperties', 'DataIntersectionOf', 'DataUnionOf',
                  'ObjectOneOf', 'DataOneOf', 'SameIndividual', 'DifferentIndividuals'}

    def canonical(self, tree):
        """Structural key of an axiom: prefixed names expanded, operands of
        set-valued constructors unordered (OWL structural equality)."""
        if isinstance(tree, str):
            return expand_iri(tree, self.doc.prefixes)
        head, args = tree
        keys = [self.canonical(a) for a in args]
        if head in self._SYMMETRIC:
            # annotations stay apart from the operand set
            ann = tuple(k for k, a in zip(keys, args) if isinstance(a, tuple) and a[0] == 'Annotation')
            ops = frozenset(k for k, a in zip(keys, args) if not (isinstance(a, tuple) and a[0] == 'Annotation'))
            return (head, ann, ops)
        return (head, tuple(keys))

    def chain(self, chain, t):
        if not chain:
            raise Unsupported('empty ObjectPropertyChain')
        if len(chain) == 1:
            return [] if chain[0] == t else [f'SubObjectPropertyOf(<{chain[0]}> <{t}>)']
        lines = []
        while len(chain) > 2:
            u = self.fresh_role()
            lines.append(f'SubObjectPropertyOf(ObjectPropertyChain(<{chain[0]}> <{chain[1]}>) <{u}>)')
            chain = [u] + chain[2:]
        lines.append(f'SubObjectPropertyOf(ObjectPropertyChain(<{chain[0]}> <{chain[1]}>) <{t}>)')
        return lines

    def run(self) -> StagedOntology:
        # declared classes are known names even if no axiom uses them (A ⊑ B is then
        # simply not entailed); only names used in staged axioms are written out
        for iri in sorted(self.classes - TOP_BOTTOM):
            self.out.staged_class(iri)
        seen = set()
        line2origins = {}         # staged line -> original indexes (in order)
        for tree in self.doc.axioms:
            if tree[0] == 'Import' and tree[1]:
                self.out.imports.append(expand_iri(tree[1][0], self.doc.prefixes))
            if tree[0] in NON_LOGICAL:
                continue
            text = _source_text(tree)
            key = self.canonical(tree)
            if key in seen:       # OWL ontologies are sets of axioms
                continue
            seen.add(key)
            orig = OriginalAxiom(len(self.out.originals), text)
            self.out.originals.append(orig)
            try:
                lines = self.stage(tree)
            except Unsupported as exc:
                orig.status, orig.reason = 'ignored', str(exc)
                continue
            if not lines:
                orig.status, orig.reason = 'ignored', 'tautology'
            for line in lines:
                # several original axioms may give the same staged axiom (e.g.
                # TransitiveObjectProperty(:p) and the chain p o p -> p): it is
                # staged once and remembers all of them (see map_justifications)
                if line not in line2origins:
                    line2origins[line] = []
                if orig.index not in line2origins[line]:
                    line2origins[line].append(orig.index)
        self.out.staged = [(line, tuple(o)) for line, o in line2origins.items()]
        # The core numbers concept axioms 0..n-1 in file order, then role
        # inclusions n.. ; role chains are identified by their (r, s, t).
        # Writing them in this order makes the core's axiom numbers equal to
        # the positions in self.out.staged.
        def kind(line):
            if not line.startswith('SubObjectPropertyOf'):
                return 0
            return 2 if 'ObjectPropertyChain' in line else 1
        self.out.staged.sort(key=lambda item: kind(item[0]))  # stable sort
        return self.out


def stage_ontology(source: Path, target: Path) -> StagedOntology:
    staged = _Stager(read_document(source)).run()
    staged.write(target)
    return staged


# ---------------------------------------------------------------------------
# mapping justifications of the staged ontology back to original axioms
# ---------------------------------------------------------------------------

def minimal_sets(sets):
    """Remove duplicates and strict supersets (keeps the inclusion-minimal sets)."""
    result = []
    for s in sorted({frozenset(x) for x in sets}, key=lambda x: (len(x), sorted(x))):
        if not any(r <= s for r in result):
            result.append(s)
    return result


def map_justifications(staged_justifications, staged: StagedOntology):
    """staged axiom indexes -> original axiom indexes, minimal sets only.

    The staging rewrites each original axiom into an equivalent (or
    conservative) set of staged axioms, and a set of original axioms entails
    the subsumption iff its staged axioms include a staged justification. A
    staged axiom shared by several original axioms can be supplied by any of
    them, so the justifications of the original ontology are exactly the
    inclusion-minimal sets obtained by choosing one origin per staged axiom."""
    images = []
    for j in staged_justifications:
        # A single equivalence can supply many edges of a role path. Cover
        # each distinct origin set once. A partial superset can be discarded
        # since every remaining choice is also available to its subset.
        origins = {staged.staged[i][1] for i in j}
        required = frozenset(o[0] for o in origins if len(o) == 1)
        partial = [required]
        for choices in origins:
            if required.isdisjoint(choices):
                partial = minimal_sets(p | {i} for p in partial for i in choices)
        images.extend(partial)
    return minimal_sets(images)
