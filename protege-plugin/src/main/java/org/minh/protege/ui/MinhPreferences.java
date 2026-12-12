package org.minh.protege.ui;

import org.minh.protege.core.MinhSettings;
import org.protege.editor.core.prefs.Preferences;
import org.protege.editor.core.prefs.PreferencesManager;

/** Persists {@link MinhSettings} in Protégé's application preferences. */
public final class MinhPreferences {

    private static final String SET = "org.minh.protege";
    private static final String PYTHON = "python";
    private static final String HOME = "minhHome";
    private static final String TIMEOUT = "resolutionTimeoutMs";
    private static final String DEADLINE = "jobTimeoutSec";

    private MinhPreferences() {
    }

    private static Preferences prefs() {
        return PreferencesManager.getInstance().getApplicationPreferences(SET);
    }

    public static MinhSettings load() {
        MinhSettings s = new MinhSettings();
        try {
            Preferences p = prefs();
            s.setPythonExecutable(p.getString(PYTHON, MinhSettings.DEFAULT_PYTHON));
            String home = p.getString(HOME, "");
            if (!home.isEmpty()) {
                s.setMinhHome(home);
            }
            s.setResolutionTimeoutMs(p.getLong(TIMEOUT, MinhSettings.DEFAULT_RESOLUTION_TIMEOUT_MS));
            s.setJobTimeoutSec(p.getLong(DEADLINE, MinhSettings.DEFAULT_JOB_TIMEOUT_SEC));
        } catch (RuntimeException e) {
            // corrupt or missing preferences: keep the defaults
        }
        return s;
    }

    public static void save(MinhSettings s) {
        Preferences p = prefs();
        p.putString(PYTHON, s.getPythonExecutable());
        p.putString(HOME, s.getMinhHome());
        p.putLong(TIMEOUT, s.getResolutionTimeoutMs());
        p.putLong(DEADLINE, s.getJobTimeoutSec());
    }
}
