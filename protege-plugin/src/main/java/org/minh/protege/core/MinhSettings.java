package org.minh.protege.core;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;

/** Options of a minH run (persisted by the UI in Protégé's preferences). */
public final class MinhSettings {

    public static final String DEFAULT_PYTHON = "python3";
    public static final long DEFAULT_RESOLUTION_TIMEOUT_MS = 60_000L;
    public static final long DEFAULT_JOB_TIMEOUT_SEC = 600L;

    private String pythonExecutable = DEFAULT_PYTHON;
    private String minhHome = defaultHome();
    private long resolutionTimeoutMs = DEFAULT_RESOLUTION_TIMEOUT_MS;
    private long jobTimeoutSec = DEFAULT_JOB_TIMEOUT_SEC;

    /** $MINH_HOME, or the system property minh.home, or "". */
    public static String defaultHome() {
        String env = System.getenv("MINH_HOME");
        if (env != null && !env.isEmpty()) {
            return env;
        }
        return System.getProperty("minh.home", "");
    }

    public String getPythonExecutable() {
        return pythonExecutable;
    }

    public void setPythonExecutable(String python) {
        this.pythonExecutable = python == null || python.trim().isEmpty() ? DEFAULT_PYTHON : python.trim();
    }

    public String getMinhHome() {
        return minhHome;
    }

    public void setMinhHome(String home) {
        this.minhHome = home == null ? "" : home.trim();
    }

    public long getResolutionTimeoutMs() {
        return resolutionTimeoutMs;
    }

    public void setResolutionTimeoutMs(long ms) {
        if (ms < 0) {
            throw new IllegalArgumentException("the resolution timeout must be >= 0 (0 = unlimited)");
        }
        this.resolutionTimeoutMs = ms;
    }

    public long getJobTimeoutSec() {
        return jobTimeoutSec;
    }

    public void setJobTimeoutSec(long sec) {
        if (sec <= 0) {
            throw new IllegalArgumentException("the job deadline must be > 0 seconds");
        }
        this.jobTimeoutSec = sec;
    }

    /** justify.py of the configured minH checkout; throws with a helpful message if missing. */
    public Path justifyScript() {
        if (minhHome.isEmpty()) {
            throw new IllegalStateException("the minH home directory is not set (the minH checkout that "
                    + "contains justify.py); set it in the minH Justifications view or with $MINH_HOME");
        }
        Path script = Paths.get(minhHome).resolve("justify.py");
        if (!Files.isRegularFile(script)) {
            throw new IllegalStateException("justify.py not found in the minH home directory " + minhHome);
        }
        return script;
    }
}
