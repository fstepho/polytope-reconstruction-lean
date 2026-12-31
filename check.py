"""Exact checks for the two integer examples in A missing triangle in polytope reconstruction."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm

LABELS = "a0 a1 a2 b0 b1 b2 m0 m1 m2".split()
V = range(9)
PAIRS = set(combinations(V, 2))
Z = ((1, 0), (0, 2), (-1, -2))


def combine(k, x, l, y):
    return tuple(k * a + l * b for a, b in zip(x, y, strict=True))


def points(q):
    z = Z
    def roll(x, i):
        return x[-i:] + x[:-i]

    a = (5, -2, -2)
    m = (9, -10, 22) if q else (-9, -22, 10)
    return (
        [roll(a, i) + combine(3, z[i], 4, z[(i + 1) % 3]) for i in range(3)]
        + [roll(tuple(-x for x in a), i) + combine(3, z[i], 4, z[i - 1]) for i in range(3)]
        + [roll(m, i) + tuple(7 * x for x in z[i]) for i in range(3)]
    )


def det(rows):
    if not rows:
        return 1
    return sum(
        (-1)**j * x * det([r[:j] + r[j+1:] for r in rows[1:]])
        for j, x in enumerate(rows[0]) if x
    )


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def facets(vertices):
    """Every facet contains five affinely independent vertices."""
    rows = [v + (1,) for v in vertices]
    result = {}
    for indices in combinations(range(len(rows)), 5):
        basis = [rows[i] for i in indices]
        h = tuple((-1)**j * det([r[:j] + r[j+1:] for r in basis]) for j in range(6))
        g = gcd(*h)
        if not g:
            continue
        values = [dot(h, r) for r in rows]
        if min(values) < 0 < max(values):
            continue
        sign = 1 if max(values) == 0 else -1
        face = frozenset(i for i, v in enumerate(values) if v == 0)
        result[face] = tuple(sign * x // g for x in h)
    return result


def check(ok, label):
    if not ok:
        raise ValueError(label)


def skeleton(vertices, supports):
    indices = set(range(len(vertices)))
    check(len(set(vertices)) == len(indices), "distinct points")
    check(all(h[-1] < 0 for h in supports.values()), "origin in the interior")

    def face(*ids):
        return indices.intersection(*(f for f in supports if f.issuperset(ids)))

    check(all(face(i) == {i} for i in indices), "vertices")
    graph = {(i, j) for i, j in combinations(range(len(vertices)), 2) if face(i, j) == {i, j}}
    return graph, face


def verify(q):
    x = points(q)
    name = "Q" if q else "P"
    volume = det([v + (1,) for v in x[:6]])
    check(volume and not any(map(sum, zip(*x[:6]))), "centred simplex")
    other = points(not q)
    sides = [combine(1, Z[(i+1) % 3], -1, Z[i-1]) for i in range(3)]
    check(sorted(dot(d, d) for d in sides) == [5, 8, 17], "scalene midpoint triangle")
    v = [a[:3] for a in x[:3]]
    u = tuple(map(sum, zip(*v)))
    check(u == (1, 1, 1), "normalization of the coordinates")
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        normal = combine(1, v[i], 16, u)
        check(dot(normal, v[j]) == dot(normal, v[k]) == 0, "perpendicular bisector")
        # Seven times the midpoint, then the signed normal displacement.
        midpoint7 = combine(16, v[k], -16, v[j])
        check(combine(1, midpoint7, 3 if q else -3, normal) == tuple(7*t for t in x[6+i][:3]),
              "positions from crossings")
        check(combine(1, x[i], 1, x[i+3]) == (0, 0, 0) + tuple(2*t for t in Z[i]),
              "midpoint of the two non-neighbours of m_i")
        check(x[i][3:] == combine(1, Z[i], 2, sides[i])
              and x[i+3][3:] == combine(1, Z[i], -2, sides[i]), "projections onto the plane of the midpoints")
    supports = facets(x)
    edges, face = skeleton(x, supports)
    check(PAIRS - edges == {(i, i % 3 + 6) for i in range(6)}, "graph")
    check((face(0, 1, 2) == {0, 1, 2}) == (not q), "triangle on the a vertices")
    check((face(3, 4, 5) == {3, 4, 5}) == q, "triangle on the b vertices")
    for i in range(3):
        j = (i + 1) % 3
        check(face(i, i+6) == {i, i+6, j+3, j+6}, "quadrilateral face")
        k, l = (1, 2) if q else (2, 1)
        check(combine(k, x[i+6], 12-k, x[i]) == combine(l, x[j+6], 12-l, x[j+3]),
              "crossing diagonals")
    radii = [dot(v, v) for v in x]
    distances = {}
    for i, j in PAIRS:
        delta = combine(1, x[i], -1, x[j])
        distances[i, j] = dot(delta, delta)
    print(f"{name} · determinant {volume}, {len(supports)} facets, 9 vertices, {len(edges)} edges")
    return radii, distances, edges


def check_maps(dp, dq, edges):
    """Permute the three degree-six vertices and order their pairs of non-neighbours."""
    fp, fq = (set(facets(points(q))) for q in (False, True))
    graph_maps, metric_maps, face_maps = set(), set(), set()
    for order in permutations(range(3)):
        for pairs in product(*(permutations((i, i+3)) for i in order)):
            a, b = zip(*pairs, strict=True)
            perm = a + b + tuple(i+6 for i in order)
            image = {(i, j): tuple(sorted((perm[i], perm[j]))) for i, j in edges}
            check(set(image.values()) == edges, "graph isomorphism")
            graph_maps.add(perm)
            if all(dp[e] == dq[image[e]] for e in edges):
                metric_maps.add(perm)
            if {frozenset(perm[i] for i in f) for f in fp} == fq:
                face_maps.add(perm)
    check(len(graph_maps) == 48, "3! × 2³ permutations")
    check(metric_maps == {tuple(V)}, "lengths alone force the identity")
    check(len(face_maps) == 3 and metric_maps.isdisjoint(face_maps), "face correspondences")
    print("Of 48 graph isomorphisms, 1 preserves lengths, 3 preserve faces and none preserve both.")


def path_forms(q, edges, weights):
    """Include the three longer paths as well as the nine in Lemma 1."""
    lam, alpha, beta = (Fraction(2), 11, 10) if q else (Fraction(1, 2), 5, Fraction(11, 2))
    paths = {}
    for i in range(3):
        for k in range(4):
            b = 3 + (i+k+1) % 3
            v = {i: Fraction(1, alpha), b: lam**(-k) / beta}
            for j in range(1, k+1):
                v[6 + (i+j) % 3] = lam**(-j)
            if k <= 1:
                check(Fraction(1, 2) < v[i] / v[b] < 2, "endpoint ratio")
            if k <= 2:
                at_s = weights[i]*v[i] + weights[b]*v[b]
                check((weights[i] + weights[b])*at_s > 0, "path sign at s")
            paths[frozenset(v)] = v
    check(len(paths) == 12, "twelve distinct paths")
    quads = [(i, i+6, 3+(i+1) % 3, 6+(i+1) % 3) for i in range(3)]
    for target in [(i,) for i in V] + list(edges) + quads:
        covered = set().union(*(p for p in paths if p.isdisjoint(target)))
        check(covered == set(V).difference(target), f"paths avoiding {target}")

    forms = paths.copy()
    for i in range(3):
        b = 3 + (i+1) % 3
        extra = {6+i: 1, 6+(i+1) % 3: lam**2, 6+(i+2) % 3: lam}
        if q:
            extra[i] = (lam**3 - 1) / alpha
        else:
            extra[b] = (1 - lam**3) / beta
        # Subtracting paths with the same endpoints cancels a in P and b in Q.
        long = paths[frozenset((i, b, 6, 7, 8))]
        short = paths[frozenset((i, b))]
        check(all(lam**3 * long[j] - min(1, lam**3) * short.get(j, 0) == extra.get(j, 0)
                  for j in long), "difference of paths")
        forms[frozenset(extra)] = extra
    for v in forms.values():
        check(min(v.values()) > 0, "strict positivity on support")
        for i in range(3):
            j = (i+1) % 3
            check(v.get(i+6, 0) + alpha*v.get(i, 0) == lam*v.get(j+6, 0) + beta*v.get(j+3, 0),
                  "balance at crossing")
    return forms


def visible_supports(x, q, edges, weights, forms):
    """Compare minimal supports with the facets computed by minors."""
    # Paths with three m vertices have five points. The other nine paths
    # and three exceptional supports should give all facet complements.
    minimal = {p: v for p, v in forms.items() if len(p) <= 4}
    old = facets(x[:9])
    check(len(minimal) == 12 and set(minimal) == {frozenset(V) - f for f in old},
          "nine paths and three exceptional supports")
    visible = set()
    for f, h in old.items():
        p = frozenset(V) - f
        v = minimal[p]
        # facets() uses outward normals. Reverse them to match the paper
        # and compare the evaluations at s.
        values = [-dot(h, u + (1,)) for u in x]
        j = next(iter(p))
        scale = Fraction(values[j], v[j])
        check(scale > 0 and all(scale*v.get(i, 0) == values[i] for i in V),
              "facet function up to positive scaling")
        check(values[9] != 0 and 12*values[9] == scale*dot(weights, [v.get(i, 0) for i in range(6)]),
              "strict sign at s")
        if values[9] < 0:
            visible.add(p)
    check(visible == {frozenset((1, 5)), frozenset((2, 6, 4)), frozenset((1, 8, 6, 4)),
                      frozenset((1 if q else 4, 6, 7, 8))}, "four facets visible from s")
    for edge in edges:
        avoiding = {p for p in minimal if p.isdisjoint(edge)}
        check(set().union(*avoiding) == set(V).difference(edge), "cover by minimal supports")
        check(avoiding - visible, "positive correction for each old edge")
    check(all(any(i not in p for p in visible) for i in V), "each vertex on a visible facet")
    return visible


def check_forms(x, q, edges):
    """Check the affine functions on the coordinates and test visibility."""
    weights = (7, -2, 1, 7, -2, 1)
    check([dot(weights, column) for column in zip(*x[:6])] == [12*u for u in x[9]],
          "coordinates of the tenth vertex")
    assignments = path_forms(q, edges, weights)
    for v in assignments.values():
        scale = lcm(*(t.denominator for t in v.values()))
        rows = [x[i] + (1, int(scale*v.get(i, 0))) for i in V]
        for i in range(6, 9):
            check(det(rows[:6] + [rows[i]]) == 0, "affine values")

    return visible_supports(x, q, edges, weights, assignments)


def tenth(q, edges):
    x = points(q) + [(0, 0, 0, 1, -1)]
    check((0, 0, 0) + combine(2, Z[0], -1, Z[1]) == tuple(2*t for t in x[9]), "s = c₀ − c₁/2")
    visible = check_forms(x, q, edges)
    supports = facets(x)
    graph, face = skeleton(x, supports)
    check(graph == edges | {(i, 9) for i in V}, "ten-vertex graph")
    counts = [sum(i in f for f in supports) for i in range(10)]
    check(len(supports) == 22 and max(counts) == 15 - q, "facet incidences")
    missing = {(i, j) for i, j in edges if face(i, j, 9) != {i, j, 9}}
    marked = {e for e in edges if all(not p.isdisjoint(e) for p in visible)}
    check(marked == missing, "four-support test versus faces on ten vertices")
    check(marked == {(1, 4), (1, 6), (5, 6), (1, 2) if q else (4, 5)}, "cycle and tree")
    failures = [sum(i in pair for pair in missing) for i in V]
    check(max(failures) == 2 + q, "missing triangles at the universal vertex")
    print("Q10" if q else "P10", "· 39 edges, 22 facets, incidences", counts)
    print("Four visible facets from s · marked edges", "form a tree" if q else "form a cycle",
          sorted((LABELS[i], LABELS[j]) for i, j in missing))
    return [dot(x[9], v) for v in x]


def main():
    rp, dp, ep = verify(False)
    rq, dq, eq = verify(True)
    check(rp == rq and len(set(rp)) == 9, "radii")
    check(ep == eq and all(dp[e] == dq[e] for e in ep), "edges")
    check(sorted(dp.values()) == sorted(dq.values()), "distance multiset")
    print("Squared radii", rp)
    for i, j in sorted(PAIRS - ep):
        check(dp[i, j] - dq[i, j] == (84 if i < 3 else -84), "variation")
        print(f"{LABELS[i]} {LABELS[j]}  {dp[i, j]} → {dq[i, j]}")

    def sums(d):
        return [sum(v for e, v in d.items() if i in e) for i in V]

    check(sums(dp)[0] == 3939 and 3939 not in sums(dq), "sum of squared distances")
    check((min(sums(dp)), min(sums(dq))) == (3315, 3378), "unlabelled minima")
    print("Sums of squares in P and Q", sums(dp), sums(dq))
    incident = sums({e: dp[e] for e in ep})
    check(len(set(incident)) == 9, "distinct incident sums")
    print("Sums of squares over incident edges only", incident)
    check_maps(dp, dq, ep)
    check(tenth(False, ep) == tenth(True, eq), "measurements at the tenth vertex")


if __name__ == "__main__":
    main()
