"""Every empirical model is the division of a section on a finite cover of the graph of overlaps.

A scenario has variables, contexts (sets of variables) and admissible joint values on each context.
Its graph of overlaps has a node for every context and for every non-empty intersection of two
contexts, and an edge from a context to every overlap it contains. A k-fold cover of this graph has
k copies of every node, and over every edge a bijection between the copies of its two ends. A section
of the cover gives every copy of a context an admissible joint value and every copy of an overlap a
value, so that each copy of a context restricts to the copy of the overlap it is joined to.
Averaging a section over the k copies gives an empirical model of the scenario (its descent).

build_cover goes the other way: from an empirical model with probabilities in k-ths it builds a
k-fold cover and a section whose descent is the model. With mode="weak" the overlaps are the single
variables only, the graph is the factor graph of the scenario, and the same construction applies to
weakly compatible families. This is the graph-cover characterisation of pseudo-marginals of coding
theory (Koetter and Vontobel; Vontobel 2013), read for scenarios.

Part 1: a loop (three variables, neighbours different): the cover is the loop run twice.
Part 2: random scenarios with pairs as contexts: vertices of the polytope of models, found by
        linear programming with random objectives, are rebuilt as sections of covers.
Part 3: Gibbard-Satterthwaite, one voter, three alternatives: the random top two is contextual
        and is the descent of a deterministic strategy-proof rule on a double cover.
Part 4: Arrow's scenario, three alternatives, three voters: the coin rule is the descent of a
        deterministic rule on a double cover of the factor graph (weak mode); it is not an
        empirical model, and random dictatorship, which is one, gives three disjoint copies.
Part 5: a scenario whose contexts overlap in pairs of variables, on a simply connected complex
        (the four faces of a tetrahedron): a contextual model and its cover.
Used in notes/consistency/covers-and-division.md, Section 3.
Run: python3 overlap_covers.py   (needs numpy, scipy; a few seconds)
"""
import itertools
import random
from fractions import Fraction
from math import lcm

import numpy as np
from scipy.optimize import linprog


# ------------------------------------------------------------------ scenarios and models
def overlaps(contexts, mode):
    """Nodes of the second kind: single variables (weak) or intersections of two contexts (full)."""
    if mode == "weak":
        return sorted({frozenset([v]) for c in contexts for v in c}, key=sorted)
    out = set()
    for c, d in itertools.combinations(contexts, 2):
        if c & d:
            out.add(c & d)
    return sorted(out, key=lambda f: (len(f), sorted(f)))


def restrict(c, value, f):
    """value: tuple over sorted(c); returns the tuple over sorted(f)."""
    order = sorted(c)
    return tuple(value[order.index(v)] for v in sorted(f))


def marginal(c, dist, f):
    out = {}
    for value, w in dist.items():
        r = restrict(c, value, f)
        out[r] = out.get(r, 0) + w
    return {r: w for r, w in out.items() if w}


def is_compatible(contexts, model, mode):
    seen = {}
    for c in contexts:
        for f in overlaps(contexts, mode):
            if f <= c:
                m = marginal(c, model[c], f)
                if seen.setdefault(f, m) != m:
                    return False
    return True


# ------------------------------------------------------------------ the cover
def build_cover(contexts, model, mode="full"):
    """Returns k, the values of the copies (sec), and the bijections (glue): glue[(c, f)][i] = j
    joins copy i of context c to copy j of overlap f."""
    k = lcm(*[w.denominator for c in contexts for w in model[c].values()])
    copies = lambda dist: [v for v in sorted(dist) for _ in range(int(dist[v] * k))]
    sec, glue = {}, {}
    for c in contexts:
        sec[c] = copies(model[c])
    for f in overlaps(contexts, mode):
        for c in contexts:
            if f <= c:
                if f not in sec:
                    sec[f] = copies(marginal(c, model[c], f))
                free = {}
                for j, v in enumerate(sec[f]):
                    free.setdefault(v, []).append(j)
                glue[(c, f)] = [free[restrict(c, v, f)].pop(0) for v in sec[c]]
    return k, sec, glue


def check_cover(contexts, admissible, model, k, sec, glue):
    """The three facts: a k-fold cover, a section of it, and the model as its descent."""
    for (c, f), g in glue.items():
        assert sorted(g) == list(range(k)), "not a bijection"
        assert all(restrict(c, sec[c][i], f) == sec[f][g[i]] for i in range(k)), "not a section"
    for c in contexts:
        assert all(admissible(c, v) for v in sec[c]), "not admissible"
        assert {v: Fraction(sec[c].count(v), k) for v in set(sec[c])} == model[c], "descent differs"
    return True


def components(contexts, k, glue):
    """Connected components of the cover, as sets of (node, copy)."""
    parent = {}
    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for (c, f), g in glue.items():
        for i in range(k):
            parent[find((c, i))] = find((f, g[i]))
    for c in contexts:
        for i in range(k):
            find((c, i))
    return len({find(x) for x in parent})


def base_components(contexts, glue):
    parent = {}
    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for c in contexts: find(c)
    for (c, f) in glue: parent[find(c)] = find(f)
    return len({find(x) for x in parent})


def global_sections(variables, values, contexts, admissible):
    out = []
    for vals in itertools.product(*[values[v] for v in variables]):
        s = dict(zip(variables, vals))
        if all(admissible(c, tuple(s[v] for v in sorted(c))) for c in contexts):
            out.append(s)
    return out


def is_mixture(contexts, model, sections):
    """Is the model a mixture of the given global sections? (linear program)"""
    if not sections: return False
    rows, rhs = [], []
    for c in contexts:
        support = sorted({tuple(s[v] for v in sorted(c)) for s in sections} | set(model[c]))
        for val in support:
            rows.append([1.0 if tuple(s[v] for v in sorted(c)) == val else 0.0 for s in sections])
            rhs.append(float(model[c].get(val, 0)))
    res = linprog(np.zeros(len(sections)), A_eq=np.array(rows), b_eq=np.array(rhs), bounds=(0, None), method="highs")
    return res.status == 0


def report(name, contexts, admissible, model, mode="full", sections=None):
    k, sec, glue = build_cover(contexts, model, mode)
    check_cover(contexts, admissible, model, k, sec, glue)
    comp, base = components(contexts, k, glue), base_components(contexts, glue)
    line = f"  {name}: {k}-fold cover, section and descent verified; components of the cover {comp} over {base} of the base"
    if sections is not None:
        line += f"; global sections of the base {len(sections)}, model is a mixture of them: {is_mixture(contexts, model, sections)}"
    print(line)
    return k, sec, glue


# ------------------------------------------------------------------ Part 1
def part1():
    print("Part 1. A loop of three variables with values 0, 1, neighbours different")
    V = ["x0", "x1", "x2"]
    contexts = [frozenset(p) for p in (("x0", "x1"), ("x1", "x2"), ("x0", "x2"))]
    adm = lambda c, v: v[0] != v[1]
    model = {c: {(0, 1): Fraction(1, 2), (1, 0): Fraction(1, 2)} for c in contexts}
    secs = global_sections(V, {v: [0, 1] for v in V}, contexts, adm)
    k, sec, glue = report("uniform model", contexts, adm, model, sections=secs)
    twisted = sum(g != list(range(k)) for g in glue.values())
    print(f"  bijections that exchange the two copies: {twisted} of {len(glue)} (an odd number around the loop: the hexagon)")


# ------------------------------------------------------------------ Part 2
def part2(trials=200, seed=1):
    print("Part 2. Random scenarios with pairs as contexts, vertices of the polytope of models")
    rng = random.Random(seed); done = contextual = 0; ks = {}
    while done < trials:
        n = rng.randint(4, 6); d = rng.randint(2, 3)
        V = list(range(n))
        edges = [frozenset(e) for e in itertools.combinations(V, 2) if rng.random() < 0.6]
        if len(edges) < n: continue
        rel = {e: {p for p in itertools.product(range(d), repeat=2) if rng.random() < 0.6} for e in edges}
        if any(not r for r in rel.values()): continue
        adm = lambda c, v: v in rel[c]
        cols = [(e, p) for e in edges for p in sorted(rel[e])]
        used = sorted({v for e in edges for v in e})
        mcol = {(v, a): len(cols) + i for i, (v, a) in enumerate((v, a) for v in used for a in range(d))}
        A, b = [], []
        for e in edges:
            row = np.zeros(len(cols) + len(mcol)); row[[i for i, (f, p) in enumerate(cols) if f == e]] = 1
            A.append(row); b.append(1)
            for pos, v in enumerate(sorted(e)):
                for a in range(d):
                    row = np.zeros(len(cols) + len(mcol))
                    row[[i for i, (f, p) in enumerate(cols) if f == e and p[pos] == a]] = 1
                    row[mcol[(v, a)]] = -1; A.append(row); b.append(0)
        obj = np.array([rng.random() for _ in range(len(cols) + len(mcol))])
        res = linprog(obj, A_eq=np.array(A), b_eq=np.array(b), bounds=(0, None), method="highs-ds")
        if res.status != 0: continue
        x = [Fraction(float(t)).limit_denominator(60) for t in res.x[:len(cols)]]
        model = {e: {p: x[i] for i, (f, p) in enumerate(cols) if f == e and x[i]} for e in edges}
        if any(sum(m.values()) != 1 for m in model.values()) or not is_compatible(edges, model, "full"): continue
        k, sec, glue = build_cover(edges, model)
        check_cover(edges, adm, model, k, sec, glue)
        secs = global_sections(V, {v: range(d) for v in V}, edges, adm)
        contextual += not is_mixture(edges, model, secs)
        ks[k] = ks.get(k, 0) + 1; done += 1
    print(f"  {done} vertices rebuilt as sections of covers, all verified; contextual among them: {contextual}; cover degrees: {dict(sorted(ks.items()))}")


# ------------------------------------------------------------------ Part 3
def part3():
    print("Part 3. Gibbard-Satterthwaite, one voter, three alternatives: the random top two")
    R = ["".join(r) for r in itertools.permutations("abc")]
    contexts = [frozenset(p) for p in itertools.combinations(R, 2)]
    weakly = lambda r, x, y: r.index(x) <= r.index(y)          # the voter with ranking r likes x at least as much as y
    def adm(c, v):
        s, t = sorted(c)
        return weakly(s, v[0], v[1]) and weakly(t, v[1], v[0])  # no gain by switching in either direction
    half = Fraction(1, 2)
    model = {}
    for c in contexts:
        s, t = sorted(c)
        for perm in ((0, 1), (1, 0)):                            # a joint draw in halves: match first and second choices
            pairs = [(s[i], t[perm[i]]) for i in range(2)]
            if all(adm(c, p) for p in pairs):
                model[c] = {}
                for p in pairs: model[c][p] = model[c].get(p, 0) + half
                break
        assert c in model
    assert is_compatible(contexts, model, "full")
    secs = global_sections(R, {r: "abc" for r in R}, contexts, adm)
    k, sec, glue = report("random top two", contexts, adm, model, sections=secs)
    crossed = sorted({tuple(sorted(c)) for (c, f), g in glue.items() if g != list(range(k))})
    print(f"  the rule on the cover: copy 0 of a ranking elects {[sec[frozenset([r])][0][0] for r in R]}, copy 1 elects {[sec[frozenset([r])][1][0] for r in R]} (rankings {R})")
    print(f"  pairs of rankings whose two draws exchange the copies: {len(crossed)} of {len(contexts)}")


# ------------------------------------------------------------------ Part 4
def part4():
    print("Part 4. Arrow's scenario, three alternatives, three voters")
    R = list(itertools.permutations("abc")); N = 3
    issues = [("a", "b"), ("b", "c"), ("c", "a")]
    bit = lambda r, j: int(r.index(issues[j][0]) < r.index(issues[j][1]))
    profiles = list(itertools.product(R, repeat=N))
    var = lambda prof, j: (j, tuple(bit(r, j) for r in prof))    # the variable: issue and column
    ctx = {prof: frozenset(var(prof, j) for j in range(3)) for prof in profiles}
    contexts = sorted(set(ctx.values()), key=sorted)
    def adm(c, v):
        cols = sorted(c)
        if len(set(v)) == 1: return False
        return all(v[i] == col[0] for i, (j, col) in enumerate(cols) if len(set(col)) == 1)   # unanimity
    half = Fraction(1, 2)
    coin = {}
    for c in contexts:
        target = [Fraction(col[0]) if len(set(col)) == 1 else half for j, col in sorted(c)]
        triples = [v for v in itertools.product((0, 1), repeat=3) if adm(c, v)]
        for v, w in itertools.combinations_with_replacement(triples, 2):
            if all(Fraction(v[i] + w[i], 2) == target[i] for i in range(3)):
                coin[c] = {v: Fraction(1)} if v == w else {v: half, w: half}; break
        assert c in coin
    print(f"  coin rule: weakly compatible {is_compatible(contexts, coin, 'weak')}, fully compatible with these lotteries {is_compatible(contexts, coin, 'full')}")
    report("coin rule on the factor graph (weak mode)", contexts, adm, coin, mode="weak")
    third = Fraction(1, 3)
    rd = {}
    for prof, c in ctx.items():
        dist = {}
        for r in prof:
            v = tuple(bit(r, j) for j, col in sorted(c)); dist[v] = dist.get(v, 0) + third
        rd[c] = dist
    assert is_compatible(contexts, rd, "full")
    k, sec, glue = report("random dictatorship (full mode)", contexts, adm, rd)
    print(f"  (its copies can be sorted by dictator; the construction does not sort them, so the count of components is of this gluing only)")


# ------------------------------------------------------------------ Part 5
def part5(seed=3):
    print("Part 5. Contexts overlapping in pairs: the four faces of a tetrahedron, values 0, 1, every value admissible")
    V = [0, 1, 2, 3]
    contexts = [frozenset(c) for c in itertools.combinations(V, 3)]
    adm = lambda c, v: True
    cols = [(c, v) for c in contexts for v in itertools.product((0, 1), repeat=3)]
    A, b = [], []
    for c in contexts:
        A.append([1.0 if d == c else 0.0 for d, v in cols]); b.append(1)
    for c, d in itertools.combinations(contexts, 2):
        f = c & d
        for val in itertools.product((0, 1), repeat=len(f)):
            A.append([(1.0 if e == c and restrict(c, v, f) == val else 0.0) - (1.0 if e == d and restrict(d, v, f) == val else 0.0) for e, v in cols]); b.append(0)
    secs = global_sections(V, {v: [0, 1] for v in V}, contexts, adm)
    rng = random.Random(seed)
    for _ in range(200):
        res = linprog(np.array([rng.random() - 0.5 for _ in cols]), A_eq=np.array(A), b_eq=np.array(b), bounds=(0, None), method="highs-ds")
        x = [Fraction(float(t)).limit_denominator(24) for t in res.x]
        model = {c: {v: x[i] for i, (d, v) in enumerate(cols) if d == c and x[i]} for c in contexts}
        if all(sum(m.values()) == 1 for m in model.values()) and is_compatible(contexts, model, "full") and not is_mixture(contexts, model, secs):
            break
    else:
        print("  no contextual vertex found"); return
    for c in contexts:
        print(f"    face {sorted(c)}: " + ", ".join(f"{''.join(map(str, v))}: {w}" for v, w in sorted(model[c].items())))
    k, sec, glue = report("a contextual vertex", contexts, adm, model, sections=secs)
    print("  the faces of a tetrahedron form a sphere, which has no covers but the trivial ones; the cover above is of the graph of overlaps")


if __name__ == "__main__":
    part1(); part2(); part3(); part4(); part5()
