package org.minh.protege.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicReference;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;

/** Process handling of {@link MinhJob}: cancellation, deadline, temporary files, encodings. */
class MinhJobTest {

    private static final String NS = "http://example.org/onto#";

    private final OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
    private final OWLDataFactory df = manager.getOWLDataFactory();

    @TempDir
    Path tmp;

    private OWLClass cls(String n) {
        return df.getOWLClass(IRI.create(NS + n));
    }

    private OWLOntology smallOntology() throws Exception {
        OWLOntology o = manager.createOntology(IRI.create("http://example.org/onto"));
        manager.addAxiom(o, df.getOWLSubClassOfAxiom(cls("A"), cls("B")));
        return o;
    }

    /** A minH home whose "python" prints a line and then hangs. */
    private MinhSettings slowFakeMinh() throws Exception {
        assumeTrue(new File("/bin/sh").canExecute(), "needs /bin/sh");
        Path home = Files.createDirectories(tmp.resolve("fakehome"));
        Files.write(home.resolve("justify.py"), "# not used\n".getBytes(StandardCharsets.UTF_8));
        Path python = home.resolve("python");
        Files.write(python, "#!/bin/sh\necho fake-minh-started\nexec sleep 60\n".getBytes(StandardCharsets.UTF_8));
        assertTrue(python.toFile().setExecutable(true));
        MinhSettings s = new MinhSettings();
        s.setMinhHome(home.toString());
        s.setPythonExecutable(python.toString());
        return s;
    }

    private static List<String[]> query(String a, String b) {
        return Collections.singletonList(new String[] {a, b});
    }

    private static void waitFor(java.util.function.BooleanSupplier cond, long ms) throws InterruptedException {
        long end = System.currentTimeMillis() + ms;
        while (!cond.getAsBoolean() && System.currentTimeMillis() < end) {
            Thread.sleep(5);
        }
    }

    @Test
    void cancelStopsTheProcessAndRemovesTheWorkDirectory() throws Exception {
        MinhJob job = new MinhJob(smallOntology(), slowFakeMinh());
        AtomicReference<Throwable> thrown = new AtomicReference<>();
        Thread t = new Thread(() -> {
            try {
                job.run(query("<" + NS + "A>", "<" + NS + "B>"));
            } catch (Throwable e) {
                thrown.set(e);
            }
        });
        t.start();
        waitFor(() -> job.getWorkDir() != null && Files.exists(job.getWorkDir().resolve("minh-run.log")), 10_000);
        Path work = job.getWorkDir();
        assertNotNull(work);
        Thread.sleep(200);
        job.cancel();
        t.join(15_000);
        assertFalse(t.isAlive(), "run() must return soon after cancel()");
        assertTrue(thrown.get() instanceof InterruptedException, String.valueOf(thrown.get()));
        assertFalse(Files.exists(work), "the work directory (a copy of the ontology) must be deleted");
    }

    @Test
    void interruptingTheWorkerRemovesTheWorkDirectory() throws Exception {
        // what SwingWorker.cancel(true) does when the explanation dialog is closed
        MinhJob job = new MinhJob(smallOntology(), slowFakeMinh());
        AtomicReference<Throwable> thrown = new AtomicReference<>();
        Thread t = new Thread(() -> {
            try {
                job.run(query("<" + NS + "A>", "<" + NS + "B>"));
            } catch (Throwable e) {
                thrown.set(e);
            }
        });
        t.start();
        waitFor(() -> job.getWorkDir() != null && Files.exists(job.getWorkDir().resolve("minh-run.log")), 10_000);
        Path work = job.getWorkDir();
        Thread.sleep(200);
        t.interrupt();
        t.join(15_000);
        assertFalse(t.isAlive());
        assertTrue(thrown.get() instanceof InterruptedException, String.valueOf(thrown.get()));
        assertFalse(Files.exists(work));
    }

    @Test
    void cancelIsNeverLostWhileTheProcessStarts() throws Exception {
        MinhSettings s = slowFakeMinh();
        s.setJobTimeoutSec(30);
        OWLOntology o = smallOntology();
        for (int i = 0; i < 25; i++) {
            MinhJob job = new MinhJob(o, s);
            AtomicReference<Throwable> thrown = new AtomicReference<>();
            Thread t = new Thread(() -> {
                try {
                    job.run(query("<" + NS + "A>", "<" + NS + "B>"));
                } catch (Throwable e) {
                    thrown.set(e);
                }
            });
            t.start();
            waitFor(() -> job.getWorkDir() != null, 10_000);
            TimeUnit.MICROSECONDS.sleep((i % 5) * 700L);
            long c = System.nanoTime();
            job.cancel();
            t.join(20_000);
            long ms = (System.nanoTime() - c) / 1_000_000;
            assertFalse(t.isAlive());
            assertTrue(thrown.get() instanceof InterruptedException, "iteration " + i + ": " + thrown.get());
            assertTrue(ms < 12_000, "iteration " + i + ": run() returned " + ms + " ms after cancel()");
        }
    }

    @Test
    void deadlineMessageCarriesTheLogAndNothingIsLeft() throws Exception {
        MinhSettings s = slowFakeMinh();
        s.setJobTimeoutSec(1);
        MinhJob job = new MinhJob(smallOntology(), s);
        Exception e = null;
        try {
            job.run(query("<" + NS + "A>", "<" + NS + "B>"));
        } catch (java.io.IOException ex) {
            e = ex;
        }
        assertNotNull(e, "the deadline must raise an IOException");
        assertTrue(e.getMessage().contains("job deadline"), e.getMessage());
        assertTrue(e.getMessage().contains("fake-minh-started"), "the log must be in the message: " + e.getMessage());
        assertFalse(Files.exists(job.getWorkDir()));
    }

    @Test
    void nonAsciiClassNamesWithRealMinh() throws Exception {
        String home = System.getProperty("minh.home", "");
        assumeTrue(!home.isEmpty() && Files.isRegularFile(Paths.get(home, "justify.py")), "minH checkout not found");
        OWLOntology o = manager.createOntology(IRI.create("http://example.org/onto"));
        OWLAxiom a1 = df.getOWLSubClassOfAxiom(cls("心脏"), cls("Organé"));
        OWLAxiom a2 = df.getOWLSubClassOfAxiom(cls("Organé"), cls("Körperteil"));
        manager.addAxiom(o, a1);
        manager.addAxiom(o, a2);
        MinhSettings s = new MinhSettings();
        s.setMinhHome(home);
        s.setResolutionTimeoutMs(0);
        MinhJob job = new MinhJob(o, s);
        MinhResult r = job.run(query(OntologyExporter.className(cls("心脏")),
                OntologyExporter.className(cls("Körperteil"))));
        MinhResult.Query q = r.queries.get(0);
        assertEquals("ok", q.status, q.message);
        assertEquals(1, q.justifications.size());
        Set<OWLAxiom> got = new HashSet<>();
        for (String line : q.justifications.get(0)) {
            got.add(job.getExporter().findAxiom(line));
        }
        assertEquals(new HashSet<>(Arrays.asList(a1, a2)), got);
        assertFalse(Files.exists(job.getWorkDir()));
    }
}
