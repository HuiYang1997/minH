package org.minh.protege.core;

import java.io.File;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.concurrent.TimeUnit;
import java.util.stream.Stream;

import org.semanticweb.owlapi.model.OWLOntology;

/**
 * One run of {@code justify.py} on an ontology: export, start the Python process, wait (bounded by
 * the job deadline), read justifications.json. {@link #cancel()} may be called from another thread
 * and kills the whole process tree (python and its java children).
 */
public final class MinhJob {

    private final MinhSettings settings;
    private final OntologyExporter exporter;
    private final OWLOntology ontology;
    private volatile Process process;
    private volatile boolean cancelled;
    private Path workDir;

    public MinhJob(OWLOntology ontology, MinhSettings settings) {
        this.ontology = ontology;
        this.settings = settings;
        this.exporter = new OntologyExporter(ontology);
    }

    public OntologyExporter getExporter() {
        return exporter;
    }

    public OWLOntology getOntology() {
        return ontology;
    }

    /** The command line (exposed for tests and for the log shown to the user). */
    public List<String> command(Path ontologyFile, Path outputDir, Path queriesFile) {
        List<String> cmd = new ArrayList<>();
        cmd.add(settings.getPythonExecutable());
        cmd.add(settings.justifyScript().toString());
        cmd.add("--ontology");
        cmd.add(ontologyFile.toString());
        // the class names go through a UTF-8 file: command-line arguments are encoded
        // with the platform charset, which loses non-ASCII IRIs under e.g. LANG=C
        cmd.add("--queries");
        cmd.add(queriesFile.toString());
        cmd.add("--output-dir");
        cmd.add(outputDir.toString());
        cmd.add("--timeout-ms");
        cmd.add(Long.toString(settings.getResolutionTimeoutMs()));
        cmd.add("--json");
        return cmd;
    }

    /**
     * Computes the justifications of the subsumptions {sub, super} (class names as accepted by
     * justify.py, e.g. {@code <IRI>}).
     */
    public MinhResult run(List<String[]> subsumptions) throws IOException, InterruptedException {
        Path script = settings.justifyScript();
        workDir = Files.createTempDirectory("minh-protege-");
        try {
            Path ontologyFile = workDir.resolve("ontology.owl");
            Path out = workDir.resolve("result");
            exporter.exportTo(ontologyFile);
            Path queries = workDir.resolve("queries.txt");
            StringBuilder q = new StringBuilder();
            for (String[] s : subsumptions) {
                q.append(s[0]).append(' ').append(s[1]).append('\n');
            }
            Files.write(queries, q.toString().getBytes(StandardCharsets.UTF_8));
            List<String> cmd = command(ontologyFile, out, queries);
            Path log = workDir.resolve("minh-run.log");
            ProcessBuilder pb = new ProcessBuilder(cmd).directory(script.getParent().toFile())
                    .redirectErrorStream(true).redirectOutput(log.toFile());
            pb.environment().put("PYTHONIOENCODING", "utf-8");
            if (cancelled) {
                throw new InterruptedException("cancelled");
            }
            process = pb.start();
            if (cancelled) {
                // cancel() ran between the check above and the assignment: it saw no process
                cancel();
                throw new InterruptedException("cancelled");
            }
            boolean finished;
            try {
                finished = process.waitFor(settings.getJobTimeoutSec(), TimeUnit.SECONDS);
            } catch (InterruptedException e) {
                cancel();
                throw e;
            }
            if (!finished) {
                cancel();
                throw new IOException("minH did not finish within " + settings.getJobTimeoutSec()
                        + " s (the job deadline). Its output so far:\n" + tail(log));
            }
            if (cancelled) {
                throw new InterruptedException("cancelled");
            }
            Path json = out.resolve("justifications.json");
            if (!Files.isRegularFile(json)) {
                throw new IOException("minH failed (exit code " + process.exitValue() + "):\n" + tail(log));
            }
            return MinhResult.parse(new String(Files.readAllBytes(json), StandardCharsets.UTF_8));
        } finally {
            // the result is in memory and errors carry the log: the work directory (which holds
            // a copy of the whole ontology) is never needed afterwards
            Process p = process;
            if (p != null && p.isAlive()) {
                try {
                    p.onExit().get(10, TimeUnit.SECONDS);
                } catch (Exception ignored) {
                    // delete what we can
                }
            }
            cleanup();
        }
    }

    /**
     * Stops the process tree; safe to call at any time and more than once, and does not block.
     * SIGTERM first, so that minH can clean up its intermediate files; SIGKILL after 3 s.
     */
    public void cancel() {
        cancelled = true;
        Process p = process;
        if (p != null) {
            List<ProcessHandle> tree = new ArrayList<>();
            p.descendants().forEach(tree::add);
            tree.add(p.toHandle());
            tree.forEach(ProcessHandle::destroy);
            Thread killer = new Thread(() -> {
                try {
                    Thread.sleep(3000);
                } catch (InterruptedException ignored) {
                    // kill now
                }
                tree.forEach(h -> {
                    if (h.isAlive()) {
                        h.destroyForcibly();
                    }
                });
            }, "minh-kill");
            killer.setDaemon(true);
            killer.start();
        }
    }

    /** Deletes the temporary files of the last run (run() already does it; kept for callers). */
    public void cleanup() {
        Path dir = workDir;
        if (dir == null) {
            return;
        }
        try (Stream<Path> walk = Files.walk(dir)) {
            walk.sorted(Comparator.reverseOrder()).map(Path::toFile).forEach(File::delete);
        } catch (IOException ignored) {
            // best effort
        }
    }

    public Path getWorkDir() {
        return workDir;
    }

    private static String tail(Path log) {
        try {
            String s = new String(Files.readAllBytes(log), StandardCharsets.UTF_8);
            return s.length() > 3000 ? "..." + s.substring(s.length() - 3000) : s;
        } catch (IOException e) {
            return "(no log)";
        }
    }
}
