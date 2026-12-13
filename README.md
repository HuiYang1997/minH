# minH

**minH** computes **all justifications** of a subsumption `A ⊑ B` in an
**EL⁺ / EL⁺⁺ ontology**: every minimal set of axioms of the ontology that
entails `A ⊑ B`. You give it an ontology and one or more subsumptions; it
returns the justifications as sets of the ontology's own axioms.

It implements the hypergraph-based inference rules (H-rules) of the IJCAR 2022
paper [*Hypergraph-Based Inference Rules for Computing EL⁺-Ontology
Justifications*](https://doi.org/10.1007/978-3-031-10769-6_19) (see
[Citation](#citation)), followed by a SAT-based resolution step. The code
differs from the paper's description in places: it adds some optimizations
and simplifications (see [How it works](#how-it-works)).

```bash
python3 justify.py --ontology workspace/test/test.owl --subsumption "7 6"
```
```
Subsumption: 7 SubClassOf 6
status=ok justifications=1
Justification 1 | size=1
  EquivalentClasses(<7> ObjectIntersectionOf(<5> <6>))
```

A **Protégé plugin** is included (see [Protégé plugin](#protégé-plugin)).

---

## Contents

- [Supported ontologies (EL⁺⁺)](#supported-ontologies-el)
- [Requirements and installation](#requirements-and-installation)
- [Command line](#command-line)
- [Python API](#python-api)
- [Protégé plugin](#protégé-plugin)
- [How it works](#how-it-works)
- [Testing](#testing)
- [Changes in this version](#changes-in-this-version)
- [Project layout](#project-layout)
- [Citation](#citation)
- [Third-party components](#third-party-components)

---

## Supported ontologies (EL⁺⁺)

minH reads ontologies in **OWL 2 functional-style syntax** (in Protégé:
*File ▸ Save as… ▸ OWL Functional Syntax*). It can process **EL⁺⁺ ontologies
(the OWL 2 EL profile)**: every axiom is read, and axioms that are in EL⁺,
or can be rewritten into it without changing their meaning, are used for
reasoning:

| Axiom in the input | How minH uses it |
| --- | --- |
| `SubClassOf(C D)`, `EquivalentClasses(C1 … Cn)` over class names, `ObjectIntersectionOf`, `ObjectSomeValuesFrom` (any nesting, complex left-hand sides included) | used (n-ary equivalences and complex left-hand sides are rewritten with fresh names) |
| `SubObjectPropertyOf(r s)`, `EquivalentObjectProperties(r1 … rn)` | used (as role inclusions) |
| `SubObjectPropertyOf(ObjectPropertyChain(r1 … rn) s)`, any `n ≥ 1` | used (longer chains are split into binary chains over fresh roles) |
| `TransitiveObjectProperty(r)` | used (as `r ∘ r ⊑ r`) |
| `ObjectInverseOf`, `InverseObjectProperties`, `owl:topObjectProperty`, `owl:bottomObjectProperty` | the entire logical axiom is ignored and listed in `ignored_axioms.txt` |
| axioms with `owl:Thing` / `owl:Nothing`, `DisjointClasses`, nominals (`ObjectOneOf`, `ObjectHasValue`), `ObjectHasSelf`, `ObjectPropertyDomain/Range`, `ReflexiveObjectProperty`, `HasKey`, data properties, individuals (ABox) | **not used for reasoning**; listed in `ignored_axioms.txt` |
| declarations, annotations | not logical; skipped (axiom annotations are removed before reasoning) |
| `Import(...)` | **not followed**: merge the imports closure into one file first (the Protégé plugin does this); the output lists the imports that were not followed |

The OWL 2 regularity restriction is unnecessary for these rules. Named roles
can occur in inclusion cycles, in any position in a chain and as chain heads,
including when they are transitive. For classification only, minH gives ELK
one representative per group of mutually included roles. Tracing uses the
original roles so that alternative inclusion paths yield their own proofs.

An IRI may be used both as a class and as an object property (punning).
Axioms that are equal up to prefixes or the order of operands
(`EquivalentClasses(:A :B)` / `EquivalentClasses(:B :A)`) count once, as in
the OWL API. Queries `A ⊑ owl:Thing` and `owl:Nothing ⊑ A` are `trivial`.

The justifications are always reported as the **original axioms** of the
input (a rewritten axiom is reported as written in the input file).

What this means for the result: all justifications are computed exactly for
the axioms minH uses. Each reported justification still entails `A ⊑ B` and
is minimal even if the ontology also contains ignored axioms. Justifications
that need an ignored axiom are missed. See `ignored_axioms.txt` for the
list of ignored axioms.

## Requirements and installation

* **Python ≥ 3.8** with `tqdm` (`pip install -r requirements.txt`);
  `pytest` to run the tests.
* **Java ≥ 8** on the `PATH` (ELK classifier and the resolution jar). Tested
  with Python 3.12 and OpenJDK 17 and 21.
* No Docker, no build step: clone the repository and run `justify.py`.

```bash
git clone https://github.com/HuiYang1997/minH.git
cd minH
pip install -r requirements.txt
python3 justify.py --ontology workspace/test/test.owl --subsumption "7 6" --subsumption "7 5"
```

## Command line

```
python3 justify.py --ontology ONTOLOGY.owl --subsumption "SUB SUPER" [--subsumption ...]
                   [--queries FILE] [--output-dir DIR] [--timeout-ms MS] [--json]
                   [--keep-work] [--verbose]
```

| Option | Meaning |
| --- | --- |
| `-o`, `--ontology` | the ontology (OWL functional-style syntax) |
| `-s`, `--subsumption "SUB SUPER"` | a subsumption to justify; repeatable. Class names may be full IRIs (`<http://…#Heart>` or bare), prefixed names (`ex:Heart`) or the IRI fragment (`Heart`) if it is unambiguous |
| `-q`, `--queries FILE` | one `SUB SUPER` per line (`#` comments allowed) |
| `--output-dir` | output directory, default `minH_output` |
| `--timeout-ms` | time limit of the resolution step per subsumption (default 60000; `0` = none). A subsumption that hits it gets status `timeout` and the justifications found so far |
| `--json` | print the result as JSON on stdout |
| `--keep-work` | keep the intermediate files in `OUTPUT/work/` |
| `--verbose` | show the output of the minH core and of ELK |

Output files in `--output-dir`:

* `justifications.txt` – all justifications of every subsumption, as the original axioms;
* `justifications.json` – the same in JSON (`queries[i].status` is `ok`,
  `trivial` (`A ⊑ A`), `not_entailed`, `timeout` or `error`);
* `ignored_axioms.txt` – axioms not used for reasoning, with the reason;
* `work/` (with `--keep-work` or after an error) – the staged ontology
  (`staged/`, `staged_axioms.tsv`, `names.tsv`), the minH data, the CNF
  encoding of every subsumption (`queries/N/cnf/encoding.cnf|.assumptions|.q`,
  `approximate_module.txt`) and the resolution output (`queries/N/sat/`).

The exit code is 0 unless a subsumption ended with `error`.

## Python API

```python
from src.pipeline import Justifier

j = Justifier("workspace/test/test.owl", "work_dir")   # parse + preprocess once
r = j.justify("7", "6", timeout_ms=60000)               # then any number of queries
print(r.status)                                          # ok / trivial / not_entailed / timeout / error
for just in r.justifications:                            # lists of original axiom indexes
    print([j.original_axiom(i) for i in just])
```

The original low-level interface (the clauses of the H-rules, before
resolution) is still available, see `example.py`:

```python
from minH import trace_inference
T = trace_inference("workspace/test/", "test")          # run from the repository root
result, s_a, goal_id = T.trace_inference_rules([['7', '6'], ['7', '5']])
# result: {conclusion: [premise set 1, premise set 2, ...]}, s_a: answer literals,
# goal_id: the literals of the queries
```

## Protégé plugin

`protege-plugin/` is a plugin for **Protégé Desktop 5.6** (built against
5.6.6). It adds

* **minH justifications** to Protégé's explanation dialog: click the **?**
  next to a subclass axiom `A ⊑ B` (asserted or inferred, e.g. in the class
  hierarchy after running a reasoner) and choose *minH justifications*;
* the view **Window ▸ Views ▸ Ontology views ▸ minH Justifications**: pick a
  subclass and a superclass from the class hierarchy and compute their
  justifications; the view also holds the settings (Python executable, minH
  home directory, resolution timeout, job deadline).

Justifications are shown with Protégé's rendering of the axioms. The plugin
exports the imports closure of the active ontology, runs `justify.py` of a
minH checkout in a separate process and maps the result back to the axioms
of the ontology.

**Install.** Copy `protege-plugin/dist/minh-protege-plugin-1.0.0.jar` (or
your own build) into the `plugins/` directory of Protégé (on macOS
`Protégé.app/Contents/Java/plugins`) and restart Protégé. Set the *minH home*
in the minH Justifications view once (or start Protégé with the environment
variable `MINH_HOME=/path/to/minH`); Python 3 with `tqdm` and Java must be
installed.

**Build** (Maven 3, JDK ≥ 11):

```bash
cd protege-plugin
mvn package            # runs the unit tests and an end-to-end test with ../justify.py
cp target/minh-protege-plugin-1.0.0.jar dist/
```

## How it works

```
ontology (EL++)  ──staging──▶  EL+ ontology (safe names, one axiom per line)
                                   │ normalization, ELK classification
                                   ▼
                     hypergraph + subsumer sets S(A)
                                   │ H-rules, traced backwards from A ⊑ B
                                   ▼
                     Horn clauses: conclusion ← premises (CNF)
                                   │ SAT-based resolution
                                   ▼
             minimal sets of axiom literals ──▶ original axioms (minimal sets)
```

1. **Staging** (`src/staging.py`) parses the functional-syntax document,
   renames entities to safe internal names, rewrites the EL⁺⁺ axioms listed
   above into EL⁺ and remembers the original axiom of every staged axiom.
2. **Preprocessing** (`src/normalize_given_ontology_NoEdgeForRole.py`,
   `src/transform_class_NoEdgeForRole.py`): normalization, classification
   with ELK (used to restrict the search to the subsumers that matter), and
   construction of the hypergraph.
3. **Tracing** (`minH.py`, `trace_inference.trace_inference_rules`): the
   H-rules are applied backwards from the goal `A ⊑ B`; every rule instance
   becomes a Horn clause, axioms become *answer literals*. Paths of the
   hypergraph are enumerated directly (instead of being produced by rule
   applications), cycles are cut, and conclusions that hold by normalization
   alone are not traced: these are the optimizations/simplifications with
   respect to the paper.
4. **Resolution** (`pakages/resolution/cnf_to_module_tool.jar`): the CNF is
   written in the format of
   [pinpointing-experiments](https://github.com/liveontologies/pinpointing-experiments)
   and the minimal sets of answer literals that derive the goal are enumerated
   by its SAT-based resolution, packaged as a standalone jar (no Docker).
5. **Mapping back** (`src/pipeline.py`): answer literals → minH axiom ids →
   staged axioms → original axioms; images that are not inclusion-minimal are
   removed (a rewritten axiom may give several staged axioms). A staged axiom
   that comes from several original axioms (e.g. `TransitiveObjectProperty(r)`
   and `SubObjectPropertyOf(ObjectPropertyChain(r r) r)`) is staged once, and
   every choice of one of them gives a justification.

## Testing

```bash
python3 -m pytest tests                       # ~1 min: regression, staging, CLI, random ontologies
python3 tests/fuzz.py --profile full --cases 50 --axioms 12 --roles 3
python3 tests/check_real_ontology.py ONTOLOGY.owl --queries 100 \
        [--numjust numOfJust.jar --sample 3000]
cd protege-plugin && mvn package              # plugin unit + end-to-end tests
```

The plugin was also run inside Protégé 5.6.6 (Linux, Java 21): the
explanation service is registered next to Protégé's own, and the
justifications it shows for the example ontology are correct.

* `tests/el_oracle.py` is an **independent reference implementation**: an
  EL⁺ reasoner (completion rules) and Reiter's hitting-set tree enumerating
  all justifications. It shares no code with minH and is checked against
  ELK.
* `tests/fuzz.py` compares minH with the oracle on random ontologies
  (profiles `el`, `el_plus` with role inclusions and chains, `full` with
  GCIs, transitivity and long chains, and `cyclic` with a forced cycle of
  role inclusions). The two sets of justifications must be identical.
* `tests/check_real_ontology.py` checks, on a large ontology, that every
  justification entails the subsumption and is minimal, and optionally
  compares the complete sets of justifications with an ELK-proof based
  enumerator (numOfJust).

Results for this version:

* random ontologies: 300 ontologies, 1 632 subsumptions (EL, EL⁺ and full
  profiles, 8–12 axioms each): justifications identical to the oracle's;
  after the fixes of this round, 400 more ontologies, 1 952 subsumptions
  (12–14 axioms, 3 roles, more role chains): identical; then 320 ontologies
  with unrestricted (also non-regular) role hierarchies, 120 of them with
  cycles of role inclusions, 1 573 subsumptions: identical;
* adversarial testing by independent testers (reader, staging, CLI, plugin):
  the problems found are fixed and covered by tests (see *Changes*);
* GALEN (29 816 axioms, with role inclusions, role chains and transitivity):
  150 random entailed subsumptions; every justification entails the
  subsumption and is minimal, and their number equals numOfJust's (all of them
  have one justification, as had all 3 000 subsumptions sampled); after the
  role-chain fix, 100 more, with the same result;
* NCI (137 397 axioms): 80 subsumptions with 2 to 110 justifications each
  (531 in total): every justification entails the subsumption and is minimal,
  and the sets of justifications are identical to numOfJust's.

## Changes in this version

* **End-to-end program** `justify.py` (and `src/pipeline.py`): ontology +
  subsumptions → all justifications as original axioms. The resolution step
  of pinpointing-experiments is bundled as a jar; no Docker.
* **EL⁺⁺ input** via the staging step (`src/staging.py`).
* **Protégé plugin** (`protege-plugin/`).
* **Tests** (`tests/`).
* **Resolution strategy** `BOTTOM_UP` (was `THRESHOLD`): `THRESHOLD` found no
  justification of a small cyclic encoding within any time limit; on NCI and
  GALEN (250 queries) both strategies give the same justifications in about
  the same time. A resolution time limit reached before the first
  justification is reported as `timeout`, not `error`.
* **Fixes from adversarial testing** (all with tests): two original axioms
  that give the same staged axiom (`TransitiveObjectProperty(r)` and
  `r ∘ r ⊑ r`) were reported as one, losing justifications; a `#` comment
  directly after `)` was read as an axiom; `HasKey` made the whole file
  unreadable; punned IRIs (class and property) were rejected; structurally
  equal axioms counted twice; `owl:Thing`/`owl:Nothing` queries gave `error`;
  bad lines in `--queries` crashed; in the plugin, non-ASCII class names were
  corrupted under a non-UTF-8 locale, Cancel could be lost or leave the
  temporary copy of the ontology behind, and a killed run could leave files
  in `pakages/elk-tools/`.
* **Core fixes** from random and targeted tests (see `tests/test_minh.py`)
  - two names defined as the same existential (`A ≡ ∃r.B`, `C ≡ ∃r.B`)
    crashed the preprocessing (`assert last_id not in E`);
  - a name with two existential definitions (`A ≡ ∃r.B`, `A ≡ ∃s.C`) lost
    the first one, so that some subsumptions had no justification;
  - a conclusion derivable by normalization alone was treated as needing the
    axioms of its other derivations, which gave non-minimal results;
  - nested occurrences of a defined concept were replaced by the defined name
    and the definition then counted as free, which could give sets that do not
    entail the subsumption (the reuse is disabled; nested concepts get fresh
    names); the code handling this case also had an inverted condition
    (`KeyError`);
  - with two role chains with the same first role and super-role (e.g.
    `r ∘ s ⊑ r` and `r ∘ t ⊑ r`), the role paths of one chain were added to
    the next (`just_object_chain`), which gave non-minimal justifications and
    lost others;
  - ELK 0.4.3, used to classify the normalized ontology, can miss
    subsumptions (in some cases only in some runs) when roles are equivalent
    through a cycle of role inclusions and role chains are present; minH now
    gives ELK one representative role per such cycle (the roles are
    equivalent, so no subsumption between classes changes), while the tracing
    still uses the original role axioms;
  - a failure of ELK was ignored (the previous `.class` file could be read).
  - deep role cycles and long chains could exceed Python's recursion limit
    in closure computation or H-rule tracing. Both now use explicit stacks.
  - overlapping role equivalences could exhaust memory when mapping a single
    role path back to the input. The mapper now groups identical origin
    choices and minimizes partial sets as it goes.

## Project layout

```
justify.py                   command line (end to end)
minH.py                      H-rules: tracing of the inferences (core)
src/normalize_given_ontology_NoEdgeForRole.py, src/transform_class_NoEdgeForRole.py, src/tools.py
                             preprocessing (core)
src/staging.py               EL++ input -> EL+ staged ontology, axiom map
src/pipeline.py              end-to-end pipeline, CNF, resolution, mapping back
src/justification.py         older stand-alone version of the tracing (not used)
pakages/elk-tools/           ELK reasoner (standalone jar)
pakages/resolution/          SAT-based resolution (cnf_to_module_tool.jar)
protege-plugin/              Protégé plugin (Maven project; dist/ holds the built jar)
tests/                       tests, reference implementation, random ontologies
workspace/test/              example ontology
example.py                   low-level API example
```

## Citation

If you use minH, please cite:

> Hui Yang, Yue Ma, Nicole Bidoit. *Hypergraph-Based Inference Rules for
> Computing EL⁺-Ontology Justifications.* In: Automated Reasoning – 11th
> International Joint Conference, IJCAR 2022, Haifa, Israel. LNCS 13385,
> pp. 310–328. Springer, 2022.
> <https://doi.org/10.1007/978-3-031-10769-6_19>

```bibtex
@inproceedings{YangMB22,
  author    = {Hui Yang and Yue Ma and Nicole Bidoit},
  title     = {Hypergraph-Based Inference Rules for Computing {EL}$^+$-Ontology Justifications},
  booktitle = {Automated Reasoning - 11th International Joint Conference, {IJCAR} 2022, Haifa, Israel, August 8-10, 2022, Proceedings},
  series    = {Lecture Notes in Computer Science},
  volume    = {13385},
  pages     = {310--328},
  publisher = {Springer},
  year      = {2022},
  doi       = {10.1007/978-3-031-10769-6_19}
}
```

## Third-party components

* `pakages/elk-tools/elk-standalone.jar` – the
  [ELK reasoner](https://github.com/liveontologies/elk) 0.4.3, Apache License
  2.0 (`pakages/elk-tools/LICENSE.txt`).
* `pakages/resolution/cnf_to_module_tool.jar` – built from
  [pinpointing-experiments](https://github.com/liveontologies/pinpointing-experiments)
  0.1.2-SNAPSHOT (main class `org.liveontologies.pinpointing.CnfToModuleList`),
  Apache License 2.0 (`pakages/resolution/cnf_to_module_tool.LICENSE.txt`);
  it embeds further libraries (ELK, OWL API, Guava, …) under their own terms.
