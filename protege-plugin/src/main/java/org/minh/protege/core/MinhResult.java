package org.minh.protege.core;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;

/** The content of the justifications.json written by {@code justify.py}. */
public final class MinhResult {

    /** One answered subsumption. */
    public static final class Query {
        public final String subClass;
        public final String superClass;
        /** ok | trivial | not_entailed | timeout | error */
        public final String status;
        public final String message;
        public final boolean complete;
        /** Each justification is a list of axioms, as the exported functional-syntax lines. */
        public final List<List<String>> justifications;

        Query(String subClass, String superClass, String status, String message, boolean complete,
              List<List<String>> justifications) {
            this.subClass = subClass;
            this.superClass = superClass;
            this.status = status;
            this.message = message;
            this.complete = complete;
            this.justifications = Collections.unmodifiableList(justifications);
        }

        public boolean isOk() {
            return "ok".equals(status) || "trivial".equals(status);
        }
    }

    public final List<Query> queries;
    /** Axioms outside the fragment handled by minH (not used for reasoning): {axiom, reason}. */
    public final List<String[]> ignoredAxioms;

    private MinhResult(List<Query> queries, List<String[]> ignored) {
        this.queries = Collections.unmodifiableList(queries);
        this.ignoredAxioms = Collections.unmodifiableList(ignored);
    }

    public static MinhResult parse(String json) {
        Map<String, Object> root = MiniJson.parseObject(json);
        List<Query> queries = new ArrayList<>();
        for (Object q : MiniJson.getList(root, "queries")) {
            if (!(q instanceof Map)) {
                continue;
            }
            @SuppressWarnings("unchecked")
            Map<String, Object> m = (Map<String, Object>) q;
            List<Object> pair = MiniJson.getList(m, "subsumption");
            List<List<String>> justs = new ArrayList<>();
            for (Object j : MiniJson.getList(m, "justifications")) {
                List<String> axioms = new ArrayList<>();
                if (j instanceof List) {
                    for (Object a : (List<?>) j) {
                        axioms.add(String.valueOf(a));
                    }
                }
                justs.add(axioms);
            }
            queries.add(new Query(pair.size() > 0 ? String.valueOf(pair.get(0)) : "",
                    pair.size() > 1 ? String.valueOf(pair.get(1)) : "",
                    MiniJson.getString(m, "status", "error"), MiniJson.getString(m, "message", ""),
                    MiniJson.getBoolean(m, "complete", true), justs));
        }
        List<String[]> ignored = new ArrayList<>();
        for (Object o : MiniJson.getList(root, "ignored_axioms")) {
            if (o instanceof Map) {
                @SuppressWarnings("unchecked")
                Map<String, Object> m = (Map<String, Object>) o;
                ignored.add(new String[] {MiniJson.getString(m, "axiom", ""), MiniJson.getString(m, "reason", "")});
            }
        }
        return new MinhResult(queries, ignored);
    }
}
