package org.minh.protege;

import java.awt.BorderLayout;
import java.util.Collections;
import java.util.List;
import java.util.function.Function;

import javax.swing.SwingWorker;

import org.minh.protege.core.MinhJob;
import org.minh.protege.core.MinhResult;
import org.minh.protege.core.OntologyExporter;
import org.minh.protege.ui.JustificationsPanel;
import org.minh.protege.ui.MinhPreferences;
import org.protege.editor.owl.model.OWLModelManager;
import org.protege.editor.owl.ui.explanation.ExplanationResult;
import org.protege.editor.owl.ui.explanation.ExplanationService;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClassExpression;
import org.semanticweb.owlapi.model.OWLSubClassOfAxiom;

/**
 * "minH justifications" in Protégé's explanation dialog (the "?" button next to a subclass axiom,
 * asserted or inferred): all justifications of A ⊑ B for class names A, B, computed by minH.
 */
public class MinhExplanationService extends ExplanationService {

    @Override
    public void initialise() {
        // nothing to do: every explanation starts its own minH process
    }

    @Override
    public boolean hasExplanation(OWLAxiom axiom) {
        return supports(axiom);
    }

    /** A ⊑ B with named, non built-in classes A and B. */
    public static boolean supports(OWLAxiom axiom) {
        if (!(axiom instanceof OWLSubClassOfAxiom)) {
            return false;
        }
        OWLSubClassOfAxiom ax = (OWLSubClassOfAxiom) axiom;
        return named(ax.getSubClass()) && named(ax.getSuperClass());
    }

    private static boolean named(OWLClassExpression c) {
        return !c.isAnonymous() && !c.isOWLThing() && !c.isOWLNothing();
    }

    @Override
    public ExplanationResult explain(OWLAxiom axiom) {
        OWLSubClassOfAxiom ax = (OWLSubClassOfAxiom) axiom;
        OWLModelManager mm = getOWLModelManager();
        return new Result(new MinhJob(mm.getActiveOntology(), MinhPreferences.load()),
                OntologyExporter.className(ax.getSubClass().asOWLClass()),
                OntologyExporter.className(ax.getSuperClass().asOWLClass()),
                mm::getRendering);
    }

    @Override
    public void dispose() {
    }

    /** The panel shown in the explanation dialog; runs minH in the background. */
    static final class Result extends ExplanationResult {
        private final MinhJob job;
        private final SwingWorker<MinhResult, Void> worker;

        Result(MinhJob job, String sub, String sup, Function<OWLAxiom, String> renderer) {
            super();
            setLayout(new BorderLayout());
            this.job = job;
            JustificationsPanel panel = new JustificationsPanel(renderer);
            add(panel, BorderLayout.CENTER);
            panel.showMessage("Computing all justifications with minH ...");
            worker = new SwingWorker<MinhResult, Void>() {
                @Override
                protected MinhResult doInBackground() throws Exception {
                    List<String[]> q = Collections.singletonList(new String[] {sub, sup});
                    return job.run(q);
                }

                @Override
                protected void done() {
                    if (isCancelled()) {
                        return;
                    }
                    try {
                        MinhResult r = get();
                        if (r.queries.isEmpty()) {
                            panel.showMessage("minH returned no result.");
                        } else {
                            panel.showResult(r.queries.get(0), r, job.getExporter());
                        }
                    } catch (Exception e) {
                        Throwable cause = e.getCause() != null ? e.getCause() : e;
                        panel.showMessage("minH failed: " + cause.getMessage());
                    } finally {
                        job.cleanup();
                    }
                }
            };
            worker.execute();
        }

        @Override
        public void dispose() {
            worker.cancel(true);
            job.cancel();
        }
    }
}
