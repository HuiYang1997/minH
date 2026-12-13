import os
import copy


def tensor_prod(l1, l2):
    result = []
    if not l1:
        return l2
    if not l2:
        return l1
    len1, len2 = len(l1), len(l2)
    for i in range(len1):
        for j in range(len2):
            combined_path = l1[i].union(l2[j])
            result.append(combined_path)
    return result


def filter(S_in):
    l = len(S_in)
    if l < 2:
        return S_in
    S = sorted(S_in, key=lambda i: len(i), reverse=False)
    result = []
    for s in S:
        if not s:
            continue

        flag_1 = False
        for e in result:
            if len(e) > len(s):
                continue
            if e.issubset(s):
                flag_1 = True
                break
        if flag_1:
            continue
        else:
            result.append(s)
    return result


def add_e(l1, e):
    assert l1
    result = []
    for l in l1:
        l_new = copy.deepcopy(l)
        l_new.add(e)
        result.append(l_new)
    return result


def delete_c(l, c):
    result = []
    for s in l:
        if c in s:
            continue
        else:
            result.append(s)
    return result


def unfold(dic, type=None, out=None):
    """Transitive closure, or just reachable leaves when type is set.

    Use an explicit stack for deep role hierarchies and class taxonomies.
    Cache only finished searches so cycles never reuse a partial closure.
    """
    result_dic = {}
    for root, direct in dic.items():
        seen = set()
        todo = list(direct)
        while todo:
            node = todo.pop()
            if node in seen:
                continue
            seen.add(node)
            if node in result_dic:
                seen.update(result_dic[node])
            elif node in dic and node != root:
                todo.extend(dic[node])
        if type:
            seen = {node for node in seen if node not in dic}
        result_dic[root] = list(seen) if out else seen
    return result_dic


# count how many times '(some' and '(and' appears in one axiom
def count_andAsome(one_axiom, k):
    axiom_split = one_axiom.split('(')
    i = 0
    for s in axiom_split:
        if s:
            if s[0] == 'a' or s[0] == 's':
                i += 1
            if i >= k:
                return True
    return False


def trans_back(axioms):
    return axioms.replace('(implies ', 'SubClassOf(').replace('(equivalent ', 'EquivalentClasses(').replace('(some ',
                                                                                                            'ObjectSomeValuesFrom(').replace(
        '(and ', 'ObjectIntersectionOf(')


def formal_form(a):
    '''
    :param a: "some r A" or "and A B C..."
    :return: "some r A" or "ABC..."(sorted)
    '''
    # print(a)
    if a[0] == 's':
        return a
    else:
        assert a[0] == 'a'
        a_s = ''.join(sorted(a.split(' ')[1:]))
        return a_s


def mkdir(path):
    folder = os.path.exists(path)
    if not folder:
        os.makedirs(path)


def update_equi(l, a, b):
    for s in l:
        if {a, b} & s:
            s.update({a, b})
        else:
            l.append({a, b})
    return l


def collapse_role_cycles(text):
    """ELK 0.4.3 can miss subsumptions (sometimes nondeterministically) when object
    properties are equivalent through a cycle of SubObjectPropertyOf axioms and role
    chains are present. Roles of such a cycle are equivalent, so replacing each cycle
    by one representative keeps every subsumption between classes. Returns the
    rewritten text, or None if there is no cycle."""
    import re
    edges = re.findall(r'SubObjectPropertyOf\((<[^>]*>) (<[^>]*>)\)', text)
    up = {}
    for a, b in edges:
        up.setdefault(a, set()).add(b)
        up.setdefault(b, set())

    def reach(r):
        seen, todo = {r}, [r]
        while todo:
            for n in up[todo.pop()]:
                if n not in seen:
                    seen.add(n)
                    todo.append(n)
        return seen

    above = {r: reach(r) for r in up}
    rep = {}
    for r in up:
        cycle = sorted(s for s in above[r] if r in above[s])
        if len(cycle) > 1:
            rep[r] = cycle[0]
    if not rep:
        return None
    out = []
    for line in text.splitlines():
        line = re.sub(r'<[^>]*>', lambda m: rep.get(m.group(0), m.group(0)), line)
        m = re.fullmatch(r'\s*SubObjectPropertyOf\((<[^>]*>) (<[^>]*>)\)\s*', line)
        if m and m.group(1) == m.group(2):
            continue
        out.append(line)
    return '\n'.join(out) + '\n'
