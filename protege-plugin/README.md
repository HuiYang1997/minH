# minH Justifications – Protégé plugin

A [Protégé Desktop](https://protege.stanford.edu/) 5.6 plugin that computes **all
justifications** of a subsumption `A ⊑ B` between two classes of the active ontology with
[minH](../README.md).

* **Explanation service "minH justifications"**: click **?** next to a subclass axiom
  `A ⊑ B` between two named classes (asserted, or inferred after running a reasoner) and pick
  *minH justifications* in the explanation dialog.
* **View "minH Justifications"** (*Window ▸ Views ▸ Ontology views*): choose the subclass and the
  superclass from the class hierarchy (*Use selected class*), press *Compute justifications*.
  The view also holds the settings used by both: Python executable (default `python3`),
  minH home (the checkout containing `justify.py`; default `$MINH_HOME`), resolution timeout
  (ms, `0` = none) and job deadline (s). Settings are stored in Protégé's preferences.

Each justification is listed with Protégé's rendering of its axioms. Axioms that minH does not
use for reasoning (EL⁺⁺-only constructs such as `owl:Nothing`, disjointness, nominals,
domain/range; see the main README) are counted in a note under the result.

## How it works

The plugin is a thin Swing front end. For every request it writes the imports closure of the
active ontology (logical axioms without annotations, one per line, full IRIs) to a temporary
directory, writes the subsumptions to a UTF-8 file, starts `python3 justify.py --ontology …
--queries … --json` in a separate process, reads `justifications.json` and maps the returned
axiom lines back to the `OWLAxiom`s of the ontology. Closing the explanation dialog or pressing
*Cancel* stops the process tree (SIGTERM, so that minH cleans up; SIGKILL after 3 s); the job
deadline does the same when it expires. The temporary directory is always deleted.

## Requirements

* Protégé Desktop 5.6.x (Java 11+ runtime, as shipped with Protégé 5.6);
* a minH checkout, Python 3.8+ with `tqdm`, and Java on the `PATH` (used by minH).

## Install

Copy `dist/minh-protege-plugin-1.0.0.jar` into the `plugins/` directory of the Protégé
installation (macOS: `Protégé.app/Contents/Java/plugins`), restart Protégé, open the
*minH Justifications* view once and set *minH home* (or start Protégé with
`MINH_HOME=/path/to/minH`).

## Build and test

```
mvn package        # Maven 3, JDK >= 11; writes target/minh-protege-plugin-1.0.0.jar
```

The tests (`src/test/java`) need no running Protégé: they check the ontology export and the
mapping of axiom lines back to `OWLAxiom`s, the JSON parsing and HTML report, the settings and
the axioms accepted by the explanation service, and run an **end-to-end test** that builds an
ontology with the OWL API (EL⁺ axioms plus transitivity, disjointness, a domain axiom and an
annotation), runs the real `../justify.py` and checks the two expected justifications, a
non-entailed and a trivial subsumption, and the ignored axioms. `MinhJobTest` checks cancelling
(also while the process starts), the job deadline, the removal of the temporary directory and
non-ASCII class names. The end-to-end tests are skipped if `python3`/`java` are not on the
`PATH`.

The plugin was also run inside Protégé 5.6.6 (Linux, Java 21): the "minH justifications"
explanation service is registered and shows the expected justifications.
