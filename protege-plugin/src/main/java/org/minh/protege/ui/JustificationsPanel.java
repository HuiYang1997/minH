package org.minh.protege.ui;

import java.awt.BorderLayout;
import java.util.List;
import java.util.function.Function;

import javax.swing.JEditorPane;
import javax.swing.JPanel;
import javax.swing.JScrollPane;

import org.minh.protege.core.MinhResult;
import org.minh.protege.core.OntologyExporter;
import org.semanticweb.owlapi.model.OWLAxiom;

/** Shows the justifications of one subsumption (axioms rendered by Protégé when possible). */
public final class JustificationsPanel extends JPanel {

    private final JEditorPane pane = new JEditorPane("text/html", "");
    private final Function<OWLAxiom, String> renderer;

    /** @param renderer how to render an axiom of the ontology (e.g. Protégé's Manchester rendering) */
    public JustificationsPanel(Function<OWLAxiom, String> renderer) {
        super(new BorderLayout());
        this.renderer = renderer;
        pane.setEditable(false);
        add(new JScrollPane(pane), BorderLayout.CENTER);
    }

    public void showMessage(String text) {
        pane.setText("<html><body>" + escape(text).replace("\n", "<br>") + "</body></html>");
        pane.setCaretPosition(0);
    }

    public void showResult(MinhResult.Query q, MinhResult result, OntologyExporter exporter) {
        pane.setText(toHtml(q, result, exporter, renderer));
        pane.setCaretPosition(0);
    }

    /** HTML report of a query (static so that it can be unit tested without Protégé). */
    public static String toHtml(MinhResult.Query q, MinhResult result, OntologyExporter exporter,
                                Function<OWLAxiom, String> renderer) {
        StringBuilder sb = new StringBuilder("<html><body style='font-family:sans-serif'>");
        sb.append("<p><b>").append(escape(q.subClass)).append(" &#8849; ").append(escape(q.superClass))
                .append("</b><br>");
        switch (q.status) {
            case "ok":
            case "timeout":
                sb.append(q.justifications.size()).append(" justification(s)");
                break;
            case "trivial":
                sb.append("trivial: every class is a subclass of itself");
                break;
            case "not_entailed":
                sb.append("not entailed by the axioms minH can use");
                break;
            default:
                sb.append("error");
        }
        if (q.message != null && !q.message.isEmpty() && !"trivial".equals(q.status)) {
            sb.append("<br><i>").append(escape(q.message)).append("</i>");
        }
        sb.append("</p>");
        int k = 1;
        for (List<String> j : q.justifications) {
            if (j.isEmpty()) {
                continue;
            }
            sb.append("<p><b>Justification ").append(k++).append("</b> (").append(j.size())
                    .append(j.size() == 1 ? " axiom" : " axioms").append(")<ul>");
            for (String line : j) {
                OWLAxiom ax = exporter == null ? null : exporter.findAxiom(line);
                String shown = ax != null && renderer != null ? renderer.apply(ax) : line;
                sb.append("<li>").append(escape(shown)).append("</li>");
            }
            sb.append("</ul></p>");
        }
        if (result != null && !result.ignoredAxioms.isEmpty()) {
            sb.append("<p><small>").append(result.ignoredAxioms.size())
                    .append(" axiom(s) outside the EL+ fragment handled by minH were ignored "
                            + "(e.g. axioms with owl:Thing/owl:Nothing, disjointness, nominals, "
                            + "domain/range or data properties).</small></p>");
        }
        return sb.append("</body></html>").toString();
    }

    static String escape(String s) {
        if (s == null) {
            return "";
        }
        return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;");
    }
}
