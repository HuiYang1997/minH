package org.minh.protege.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.io.File;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.junit.jupiter.api.Test;
import org.minh.protege.MinhExplanationService;
import org.minh.protege.ui.JustificationsPanel;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;

class MinhPluginTest {

    private static final String NS = "http://example.org/onto#";

    private final OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
    private final OWLDataFactory df = manager.getOWLDataFactory();

    private OWLClass cls(String n) {
        return df.getOWLClass(IRI.create(NS + n));
    }

    private OWLObjectProperty prop(String n) {
        return df.getOWLObjectProperty(IRI.create(NS + n));
    }

    /**
     * Heart ⊑ ∃partOf.CirculatorySystem, CirculatorySystem ⊑ BodySystem,
     * BodySystemPart ≡ ∃partOf.BodySystem, Heart ⊑ Organ ⊓ ∃hasPart.Valve, Organ ⊑ BodySystemPart,
     * partOf transitive, plus axioms outside EL+ (disjointness, domain, annotation).
     * Heart ⊑ BodySystemPart has exactly two justifications.
     */
    private OWLOntology heartOntology() throws Exception {
        OWLOntology o = manager.createOntology(IRI.create("http://example.org/onto"));
        List<OWLAxiom> axioms = new ArrayList<>(Arrays.asList(
                df.getOWLSubClassOfAxiom(cls("Heart"), df.getOWLObjectSomeValuesFrom(prop("partOf"), cls("CirculatorySystem"))),
                df.getOWLSubClassOfAxiom(cls("CirculatorySystem"), cls("BodySystem")),
                df.getOWLEquivalentClassesAxiom(cls("BodySystemPart"), df.getOWLObjectSomeValuesFrom(prop("partOf"), cls("BodySystem"))),
                df.getOWLSubClassOfAxiom(cls("Heart"), df.getOWLObjectIntersectionOf(cls("Organ"),
                        df.getOWLObjectSomeValuesFrom(prop("hasPart"), cls("Valve")))),
                df.getOWLSubClassOfAxiom(cls("Organ"), cls("BodySystemPart")),
                df.getOWLTransitiveObjectPropertyAxiom(prop("partOf")),
                df.getOWLDisjointClassesAxiom(cls("Heart"), cls("Valve")),
                df.getOWLObjectPropertyDomainAxiom(prop("hasPart"), cls("Organ")),
                df.getOWLAnnotationAssertionAxiom(cls("Heart").getIRI(),
                        df.getOWLAnnotation(df.getRDFSLabel(), df.getOWLLiteral("heart, the organ")))));
        manager.addAxioms(o, new HashSet<>(axioms));
        return o;
    }

    @Test
    void exporterWritesOneAxiomPerLineAndFindsThemBack() throws Exception {
        OWLOntology o = heartOntology();
        OntologyExporter ex = new OntologyExporter(o);
        String doc = ex.export();
        assertTrue(doc.contains("Declaration(Class(<" + NS + "Heart>))"));
        assertTrue(doc.contains("SubClassOf(<" + NS + "CirculatorySystem> <" + NS + "BodySystem>)"));
        assertFalse(doc.contains("AnnotationAssertion"), "only logical axioms are exported");
        for (OWLAxiom ax : o.getLogicalAxioms()) {
            String line = ex.render(ax);
            assertEquals(ax, ex.findAxiom(line));
            assertEquals(ax, ex.findAxiom("  " + line.replace(" ", "   ") + " "), "whitespace is ignored");
        }
        assertEquals("<" + NS + "Heart>", OntologyExporter.className(cls("Heart")));
    }

    @Test
    void resultJsonIsParsed() {
        String json = "{\"queries\": [{\"subsumption\": [\"<a>\", \"<b>\"], \"status\": \"ok\", "
                + "\"message\": \"\", \"complete\": true, \"seconds\": 0.1, "
                + "\"justifications\": [[\"SubClassOf(<a> <b>)\"], [\"SubClassOf(<a> <c>)\", \"SubClassOf(<c> <b>)\"]]}],"
                + "\"ignored_axioms\": [{\"axiom\": \"DisjointClasses(<a> <c>)\", \"reason\": \"x\"}]}";
        MinhResult r = MinhResult.parse(json);
        assertEquals(1, r.queries.size());
        MinhResult.Query q = r.queries.get(0);
        assertEquals("<a>", q.subClass);
        assertEquals("ok", q.status);
        assertTrue(q.isOk());
        assertEquals(2, q.justifications.size());
        assertEquals(Arrays.asList("SubClassOf(<a> <c>)", "SubClassOf(<c> <b>)"), q.justifications.get(1));
        assertEquals(1, r.ignoredAxioms.size());
        String html = JustificationsPanel.toHtml(q, r, null, null);
        assertTrue(html.contains("Justification 2"));
        assertTrue(html.contains("SubClassOf(&lt;a&gt; &lt;c&gt;)"));
    }

    @Test
    void settingsValidateTheMinhHome() throws Exception {
        MinhSettings s = new MinhSettings();
        s.setMinhHome("");
        assertThrows(IllegalStateException.class, s::justifyScript);
        Path tmp = Files.createTempDirectory("minh-home");
        s.setMinhHome(tmp.toString());
        assertThrows(IllegalStateException.class, s::justifyScript);
        assertThrows(IllegalArgumentException.class, () -> s.setResolutionTimeoutMs(-1));
        assertThrows(IllegalArgumentException.class, () -> s.setJobTimeoutSec(0));
        s.setPythonExecutable("  ");
        assertEquals(MinhSettings.DEFAULT_PYTHON, s.getPythonExecutable());
    }

    @Test
    void explanationServiceOnlyHandlesNamedSubsumptions() {
        assertTrue(MinhExplanationService.supports(df.getOWLSubClassOfAxiom(cls("A"), cls("B"))));
        assertFalse(MinhExplanationService.supports(df.getOWLSubClassOfAxiom(cls("A"),
                df.getOWLObjectSomeValuesFrom(prop("r"), cls("B")))));
        assertFalse(MinhExplanationService.supports(df.getOWLSubClassOfAxiom(cls("A"), df.getOWLThing())));
        assertFalse(MinhExplanationService.supports(df.getOWLEquivalentClassesAxiom(cls("A"), cls("B"))));
    }

    private static Path minhHome() {
        String home = System.getProperty("minh.home", "");
        return home.isEmpty() ? null : Paths.get(home).toAbsolutePath().normalize();
    }

    private static boolean commandAvailable(String cmd) {
        for (String dir : System.getenv().getOrDefault("PATH", "").split(File.pathSeparator)) {
            if (Files.isExecutable(Paths.get(dir, cmd))) {
                return true;
            }
        }
        return false;
    }

    /** End-to-end: export from the OWL API, run the real justify.py, map the axioms back. */
    @Test
    void endToEndWithRealMinh() throws Exception {
        Path home = minhHome();
        assumeTrue(home != null && Files.isRegularFile(home.resolve("justify.py")), "minH checkout not found");
        assumeTrue(commandAvailable("python3") && commandAvailable("java"), "python3/java not on PATH");

        OWLOntology o = heartOntology();
        MinhSettings s = new MinhSettings();
        s.setMinhHome(home.toString());
        s.setResolutionTimeoutMs(0);
        MinhJob job = new MinhJob(o, s);
        List<String[]> queries = Arrays.asList(
                new String[] {OntologyExporter.className(cls("Heart")), OntologyExporter.className(cls("BodySystemPart"))},
                new String[] {OntologyExporter.className(cls("Heart")), OntologyExporter.className(cls("Valve"))},
                new String[] {OntologyExporter.className(cls("Heart")), OntologyExporter.className(cls("Heart"))});
        MinhResult r;
        try {
            r = job.run(queries);
        } finally {
            job.cleanup();
        }
        assertEquals(3, r.queries.size());

        MinhResult.Query q = r.queries.get(0);
        assertEquals("ok", q.status, q.message);
        assertTrue(q.complete);
        Set<Set<OWLAxiom>> got = new HashSet<>();
        for (List<String> j : q.justifications) {
            Set<OWLAxiom> axioms = new HashSet<>();
            for (String line : j) {
                OWLAxiom ax = job.getExporter().findAxiom(line);
                assertNotNull(ax, "axiom line not found in the ontology: " + line);
                axioms.add(ax);
            }
            got.add(axioms);
        }
        Set<Set<OWLAxiom>> expected = new HashSet<>();
        expected.add(new HashSet<>(Arrays.asList(
                df.getOWLSubClassOfAxiom(cls("Heart"), df.getOWLObjectSomeValuesFrom(prop("partOf"), cls("CirculatorySystem"))),
                df.getOWLSubClassOfAxiom(cls("CirculatorySystem"), cls("BodySystem")),
                df.getOWLEquivalentClassesAxiom(cls("BodySystemPart"), df.getOWLObjectSomeValuesFrom(prop("partOf"), cls("BodySystem"))))));
        expected.add(new HashSet<>(Arrays.asList(
                df.getOWLSubClassOfAxiom(cls("Heart"), df.getOWLObjectIntersectionOf(cls("Organ"),
                        df.getOWLObjectSomeValuesFrom(prop("hasPart"), cls("Valve")))),
                df.getOWLSubClassOfAxiom(cls("Organ"), cls("BodySystemPart")))));
        assertEquals(expected, got);

        assertEquals("not_entailed", r.queries.get(1).status);
        assertEquals("trivial", r.queries.get(2).status);
        assertEquals(2, r.ignoredAxioms.size(), "disjointness and domain axioms are outside EL+");
    }
}
