package org.minh.protege.core;

import java.io.IOException;
import java.io.StringWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.Map;
import java.util.TreeSet;
import java.util.regex.Pattern;

import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.functional.renderer.FunctionalSyntaxObjectRenderer;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLObject;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.util.DefaultPrefixManager;

/**
 * Writes the imports closure of an ontology in OWL functional syntax, one logical axiom per line
 * (without axiom annotations, all IRIs written in full) plus the declarations of its classes and
 * object properties, and remembers which {@link OWLAxiom} produced which line. minH reports
 * justifications as these lines, so {@link #findAxiom(String)} maps them back to the axioms of
 * the ontology.
 */
public final class OntologyExporter {

    private static final Pattern WHITESPACE = Pattern.compile("\\s+");

    private final OWLOntology ontology;
    private final StringWriter buffer = new StringWriter();
    private final FunctionalSyntaxObjectRenderer renderer;
    private final Map<String, OWLAxiom> index = new HashMap<>();

    public OntologyExporter(OWLOntology ontology) {
        this.ontology = ontology;
        this.renderer = new FunctionalSyntaxObjectRenderer(ontology, new FunctionalSyntaxDocumentFormat(), buffer);
        DefaultPrefixManager prefixes = new DefaultPrefixManager();
        prefixes.clear();  // full IRIs everywhere
        this.renderer.setPrefixManager(prefixes);
    }

    /** Renders an OWL object in functional syntax with full IRIs. */
    public synchronized String render(OWLObject object) {
        buffer.getBuffer().setLength(0);
        object.accept(renderer);
        return buffer.toString().trim();
    }

    /** Key used to compare lines: all whitespace removed. */
    public static String key(String line) {
        return line == null ? "" : WHITESPACE.matcher(line).replaceAll("");
    }

    /** The functional-syntax document; also rebuilds the line index. */
    public synchronized String export() {
        OWLDataFactory df = ontology.getOWLOntologyManager().getOWLDataFactory();
        TreeSet<String> declarations = new TreeSet<>();
        TreeSet<String> axioms = new TreeSet<>();
        index.clear();
        for (OWLOntology o : ontology.getImportsClosure()) {
            for (OWLEntity e : o.getClassesInSignature()) {
                if (!e.isBuiltIn()) {
                    declarations.add(render(df.getOWLDeclarationAxiom(e)));
                }
            }
            for (OWLEntity e : o.getObjectPropertiesInSignature()) {
                if (!e.isBuiltIn()) {
                    declarations.add(render(df.getOWLDeclarationAxiom(e)));
                }
            }
            for (OWLAxiom ax : o.getLogicalAxioms()) {
                String line = render(ax.getAxiomWithoutAnnotations());
                axioms.add(line);
                index.putIfAbsent(key(line), ax);
            }
        }
        StringBuilder sb = new StringBuilder("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\nOntology(\n");
        for (String d : declarations) {
            sb.append(d).append('\n');
        }
        for (String a : axioms) {
            sb.append(a).append('\n');
        }
        return sb.append(")\n").toString();
    }

    public void exportTo(Path file) throws IOException {
        Files.write(file, export().getBytes(StandardCharsets.UTF_8));
    }

    /** The axiom that was exported as {@code line}, or {@code null}. Requires {@link #export()}. */
    public OWLAxiom findAxiom(String line) {
        return index.get(key(line));
    }

    /** How a class is named on minH's command line. */
    public static String className(OWLEntity cls) {
        return "<" + cls.getIRI() + ">";
    }
}
