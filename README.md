# minH

**minH** computes **all justifications** of a subsumption `A ⊑ B` in an
**EL⁺ / EL⁺⁺ ontology**: every minimal set of axioms of the ontology that
entails `A ⊑ B`. Give it an ontology and subsumptions; it returns the
justifications as the ontology's own axioms.

It implements the hypergraph-based inference rules of the IJCAR 2022 paper
[*Hypergraph-Based Inference Rules for Computing EL⁺-Ontology
Justifications*](https://doi.org/10.1007/978-3-031-10769-6_19), followed by a
SAT-based resolution step. The code adds some optimizations and
simplifications to the paper's description. A **Protégé plugin** is included.

```bash
python3 justify.py --ontology workspace/test/test.owl --subsumption "7 6"
```
```
Subsumption: 7 SubClassOf 6
status=ok justifications=1
Justification 1 | size=1
  EquivalentClasses(<7> ObjectIntersectionOf(<5> <6>))
```

## Supported ontologies

Input is **OWL 2 functional-style syntax** (in Protégé: *File ▸ Save as… ▸
OWL Functional Syntax*). Any EL⁺⁺ (OWL 2 EL) ontology can be read:

| Axioms | Used for reasoning |
| --- | --- |
| `SubClassOf`, `EquivalentClasses` with `ObjectIntersectionOf`, `ObjectSomeValuesFrom` (any nesting) | yes |
| `SubObjectPropertyOf`, `EquivalentObjectProperties`, `ObjectPropertyChain` (any length), `TransitiveObjectProperty` | yes |
| `owl:Thing`/`owl:Nothing`, `DisjointClasses`, nominals, `ObjectHasSelf`, domain/range, reflexive, inverse and data properties, `HasKey`, individuals | no, listed in `ignored_axioms.txt` |

* Justifications that need an ignored axiom are not found.
* `Import(...)` is not followed: merge the imports closure into one file
  first (the Protégé plugin does this).

## Installation

Python ≥ 3.8 with `tqdm`, and Java ≥ 8 on the `PATH`. No build step.

```bash
git clone https://github.com/HuiYang1997/minH.git
cd minH
pip install -r requirements.txt
```

## Usage

```
python3 justify.py --ontology ONTOLOGY.owl --subsumption "SUB SUPER" [--subsumption ...]
                   [--queries FILE] [--output-dir DIR] [--timeout-ms MS] [--json]
```

* Class names may be full IRIs, prefixed names or unambiguous IRI fragments.
* `--queries FILE` takes one `SUB SUPER` per line.
* `--timeout-ms` limits the resolution step per subsumption (default 60000).
* Results go to `minH_output/` (`justifications.txt`, `justifications.json`,
  `ignored_axioms.txt`). Each query's status is `ok`, `trivial`,
  `not_entailed`, `timeout` or `error`.

Python API:

```python
from src.pipeline import Justifier

j = Justifier("workspace/test/test.owl", "work_dir")   # preprocess once
r = j.justify("7", "6")                                  # then query
for just in r.justifications:
    print([j.original_axiom(i) for i in just])
```

## Protégé plugin

For Protégé Desktop 5.6. Copy `protege-plugin/dist/minh-protege-plugin-1.0.0.jar`
into Protégé's `plugins/` directory and restart Protégé. Then set the *minH
home* directory in *Window ▸ Views ▸ Ontology views ▸ minH Justifications*.
Justifications are available from the **?** button next to a subclass axiom,
and from that view. See `protege-plugin/README.md` for details and building.

## How it works

1. **Staging** (`src/staging.py`): rewrite EL⁺⁺ axioms into EL⁺, remembering
   the original axiom of each rewritten axiom.
2. **Preprocessing**: normalization, classification with ELK, and
   construction of the hypergraph.
3. **Tracing** (`minH.py`): apply the H-rules backwards from `A ⊑ B` and
   encode the inferences as Horn clauses.
4. **Resolution** (`pakages/resolution/cnf_to_module_tool.jar`, from
   [pinpointing-experiments](https://github.com/liveontologies/pinpointing-experiments)):
   enumerate the minimal axiom sets that derive the goal.
5. **Mapping back** (`src/pipeline.py`): map those sets to minimal sets of
   original axioms.

## Testing

```bash
python3 -m pytest tests                     # regression, staging, CLI, random ontologies
python3 tests/fuzz.py --profile full --cases 50
python3 tests/check_real_ontology.py ONTOLOGY.owl --queries 100
cd protege-plugin && mvn package            # plugin tests
```

`tests/el_oracle.py` is an independent EL⁺ reasoner with a hitting-set
enumerator of justifications. On thousands of random ontologies, minH and
the oracle give identical justifications. On GALEN and NCI, every justification checked
entails its subsumption and is minimal. The sets of justifications are also
identical to those of numOfJust.

## Citation

> Hui Yang, Yue Ma, Nicole Bidoit. *Hypergraph-Based Inference Rules for
> Computing EL⁺-Ontology Justifications.* IJCAR 2022, LNCS 13385,
> pp. 310–328. Springer, 2022. <https://doi.org/10.1007/978-3-031-10769-6_19>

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

* `pakages/elk-tools/elk-standalone.jar`: [ELK](https://github.com/liveontologies/elk)
  0.4.3, Apache License 2.0.
* `pakages/resolution/cnf_to_module_tool.jar`: built from
  [pinpointing-experiments](https://github.com/liveontologies/pinpointing-experiments),
  Apache License 2.0; it embeds further libraries under their own terms.
