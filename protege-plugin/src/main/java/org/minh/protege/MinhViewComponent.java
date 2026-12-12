package org.minh.protege;

import java.awt.BorderLayout;
import java.awt.GridBagConstraints;
import java.awt.GridBagLayout;
import java.awt.Insets;
import java.util.Collections;
import java.util.List;

import javax.swing.JButton;
import javax.swing.JLabel;
import javax.swing.JPanel;
import javax.swing.JTextField;
import javax.swing.SwingWorker;

import org.minh.protege.core.MinhJob;
import org.minh.protege.core.MinhResult;
import org.minh.protege.core.MinhSettings;
import org.minh.protege.core.OntologyExporter;
import org.minh.protege.ui.JustificationsPanel;
import org.minh.protege.ui.MinhPreferences;
import org.protege.editor.owl.ui.view.AbstractOWLViewComponent;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLEntity;

/**
 * Window ▸ Views ▸ Ontology views ▸ minH Justifications: pick a subclass and a superclass, compute
 * all justifications of the subsumption, and configure the minH installation.
 */
public class MinhViewComponent extends AbstractOWLViewComponent {

    private final JTextField subField = new JTextField(30);
    private final JTextField supField = new JTextField(30);
    private final JTextField pythonField = new JTextField(20);
    private final JTextField homeField = new JTextField(30);
    private final JTextField timeoutField = new JTextField(8);
    private final JTextField deadlineField = new JTextField(8);
    private final JButton runButton = new JButton("Compute justifications");
    private final JButton cancelButton = new JButton("Cancel");
    private JustificationsPanel results;
    private OWLClass subClass;
    private OWLClass superClass;
    private MinhJob job;

    @Override
    protected void initialiseOWLView() {
        setLayout(new BorderLayout());
        MinhSettings s = MinhPreferences.load();
        pythonField.setText(s.getPythonExecutable());
        homeField.setText(s.getMinhHome());
        timeoutField.setText(Long.toString(s.getResolutionTimeoutMs()));
        deadlineField.setText(Long.toString(s.getJobTimeoutSec()));
        subField.setEditable(false);
        supField.setEditable(false);

        JPanel form = new JPanel(new GridBagLayout());
        GridBagConstraints c = new GridBagConstraints();
        c.insets = new Insets(2, 4, 2, 4);
        c.anchor = GridBagConstraints.WEST;
        int row = 0;
        row = addRow(form, c, row, "Subclass", subField, button("Use selected class", true));
        row = addRow(form, c, row, "Superclass", supField, button("Use selected class", false));
        row = addRow(form, c, row, "Python executable", pythonField, null);
        row = addRow(form, c, row, "minH home (contains justify.py)", homeField, null);
        row = addRow(form, c, row, "Resolution timeout (ms, 0 = none)", timeoutField, null);
        row = addRow(form, c, row, "Job deadline (s)", deadlineField, null);
        JPanel buttons = new JPanel();
        buttons.add(runButton);
        buttons.add(cancelButton);
        cancelButton.setEnabled(false);
        c.gridx = 0;
        c.gridy = row;
        c.gridwidth = 3;
        form.add(buttons, c);

        results = new JustificationsPanel(ax -> getOWLModelManager().getRendering(ax));
        results.showMessage("Select a subclass and a superclass in the class hierarchy, "
                + "then press \"Compute justifications\".\nAll justifications are also available from the "
                + "\"?\" button next to subclass axioms (explanation type \"minH justifications\").");
        add(form, BorderLayout.NORTH);
        add(results, BorderLayout.CENTER);
        runButton.addActionListener(e -> run());
        cancelButton.addActionListener(e -> cancel());
    }

    private JButton button(String label, boolean sub) {
        JButton b = new JButton(label);
        b.addActionListener(e -> {
            OWLEntity sel = getOWLWorkspace().getOWLSelectionModel().getSelectedEntity();
            if (sel instanceof OWLClass) {
                if (sub) {
                    subClass = (OWLClass) sel;
                    subField.setText(getOWLModelManager().getRendering(sel));
                } else {
                    superClass = (OWLClass) sel;
                    supField.setText(getOWLModelManager().getRendering(sel));
                }
            } else {
                results.showMessage("Select a class in a class hierarchy first.");
            }
        });
        return b;
    }

    private static int addRow(JPanel p, GridBagConstraints c, int row, String label, JTextField field, JButton extra) {
        c.gridwidth = 1;
        c.gridy = row;
        c.gridx = 0;
        p.add(new JLabel(label), c);
        c.gridx = 1;
        p.add(field, c);
        if (extra != null) {
            c.gridx = 2;
            p.add(extra, c);
        }
        return row + 1;
    }

    private MinhSettings readSettings() {
        MinhSettings s = new MinhSettings();
        s.setPythonExecutable(pythonField.getText());
        s.setMinhHome(homeField.getText());
        s.setResolutionTimeoutMs(Long.parseLong(timeoutField.getText().trim()));
        s.setJobTimeoutSec(Long.parseLong(deadlineField.getText().trim()));
        return s;
    }

    private void run() {
        if (subClass == null || superClass == null) {
            results.showMessage("Choose both a subclass and a superclass.");
            return;
        }
        MinhSettings settings;
        try {
            settings = readSettings();
            settings.justifyScript();
            MinhPreferences.save(settings);
        } catch (RuntimeException e) {
            results.showMessage("Invalid options: " + e.getMessage());
            return;
        }
        MinhJob current = new MinhJob(getOWLModelManager().getActiveOntology(), settings);
        job = current;
        String sub = OntologyExporter.className(subClass);
        String sup = OntologyExporter.className(superClass);
        runButton.setEnabled(false);
        cancelButton.setEnabled(true);
        results.showMessage("Computing all justifications with minH ...");
        new SwingWorker<MinhResult, Void>() {
            @Override
            protected MinhResult doInBackground() throws Exception {
                List<String[]> q = Collections.singletonList(new String[] {sub, sup});
                return current.run(q);
            }

            @Override
            protected void done() {
                runButton.setEnabled(true);
                cancelButton.setEnabled(false);
                if (job != current) {
                    return;
                }
                try {
                    MinhResult r = get();
                    if (r.queries.isEmpty()) {
                        results.showMessage("minH returned no result.");
                    } else {
                        results.showResult(r.queries.get(0), r, current.getExporter());
                    }
                } catch (Exception e) {
                    Throwable cause = e.getCause() != null ? e.getCause() : e;
                    results.showMessage("minH failed or was cancelled: " + cause.getMessage());
                } finally {
                    current.cleanup();
                }
            }
        }.execute();
    }

    private void cancel() {
        MinhJob j = job;
        if (j != null) {
            j.cancel();
        }
    }

    @Override
    protected void disposeOWLView() {
        cancel();
    }
}
