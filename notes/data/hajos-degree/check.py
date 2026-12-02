"""Check the fixed graph retraction and optionally Xie's finite degree-seven base.

Run with Python 3. To check the algebraic base as well, pass the local path to
the source tarball from https://arxiv.org/src/2609.14865v1.
Only the standard library is required. Nothing in the archive is executed.
"""

from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys
import tarfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(archive, path):
    name = "anc/controlled/" + path
    with archive.extractfile(name) as member:
        return json.load(member)


def seed():
    # Xie, sections 5.1, 5.3 and 8.1. Form T(4,4), then identify 5 and 18.
    edges = {(0, 4)}
    for i in range(4):
        p, q = 5 + 2*i, 6 + 2*i
        edges.update({(i, p), (i, q), (i+1, p), (i+1, q), (p, q)})
    edges.remove((7, 8))
    right = {v: 13+v if v < 7 else 12+v for v in range(13)}
    right[7] = 7
    both = edges | {tuple(sorted((right[x], right[y]))) for x, y in edges}
    both.add(tuple(sorted((8, right[8]))))
    def identify(x):
        return 5 if x == 18 else x - int(x > 18)
    return sorted({tuple(sorted((identify(u), identify(v)))) for u, v in both})


def first_round(edges):
    copies = {2: 24, 10: 25, 11: 26, 12: 27}
    retained = set(edges) - {(9, 10)}
    result = retained | {tuple(sorted((copies.get(u, u), copies.get(v, v))))
                         for u, v in retained}
    result.add((10, 25))
    return sorted(result)


SECTION = (0, 1, 2, 28, 4, 5, 6, 7, 8, 9, 10, 41, 27, 13, 14, 32, 36, 17,
           18, 19, 45, 31, 49, 35, 24, 25)


def edge(u, v):
    return tuple(sorted((u, v)))


def neighborhoods(n, edges):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors


def twin_edges(edges, neighbors):
    return sorted((u, v) for u, v in edges
                  if neighbors[u] - {v} == neighbors[v] - {u})


def compress(n, edges):
    neighbors = neighborhoods(n, edges)
    pairs = [e for e in twin_edges(edges, neighbors) if len(neighbors[e[0]]) >= 3]
    a, b = pairs[0]
    u, v = next(pair for pair in pairs if a not in pair and b not in pair)
    w = min(neighbors[a] - {b})
    duplicated = sorted((b, w, u, v))
    require(len(set(duplicated)) == 4, "overlapping duplicated labels")
    copies = {x: n + i for i, x in enumerate(duplicated)}
    retained = edges - {(a, b)}
    joined = retained | {edge(copies.get(x, x), copies.get(y, y)) for x, y in retained}
    joined.add(edge(b, copies[b]))
    fold = list(range(n)) + [a if x == b else x for x in duplicated]
    require(all(edge(fold[x], fold[y]) in edges for x, y in joined), "invalid fold")
    return joined, fold


def check_trace():
    graphs = [set(seed())]
    folds = []
    for t in range(7):
        joined, fold = compress(24 + 4*t, graphs[-1])
        graphs.append(joined)
        folds.append(fold)
    anchor = {(u, v) for u, v in graphs[1] if v < 26}
    neighbors = neighborhoods(52, graphs[7])
    twins = set(twin_edges(graphs[7], neighbors))
    require(len(anchor) == 46 and len(set(SECTION)) == 26, "wrong anchor")
    require(all(edge(SECTION[x], SECTION[y]) in graphs[7] - twins for x, y in anchor),
            "section fails to land on protected edges")
    projection = list(range(26)) + [11, 12]
    require(all(edge(projection[x], projection[y]) in anchor for x, y in graphs[1]),
            "the first graph does not retract onto the anchor")
    returns = [projection]
    for fold in folds[1:]:
        returns.append([returns[-1][v] for v in fold])
    section = list(SECTION)
    for t in range(7, 0, -1):
        require(all(edge(section[x], section[y]) in graphs[t] for x, y in anchor),
                "section is not a homomorphism")
        require(all(returns[t-1][section[x]] == x for x in range(26)),
                "the composite is not the identity")
        section = [folds[t-1][v] for v in section]
    print("Verified retractions through round seven and 46 protected section edges")


def check_graph(witness, n, edges):
    require(witness["graph"]["n"] == n, "wrong graph order")
    require(list(map(tuple, witness["graph"]["edges"])) == edges, "wrong labelled graph")


def encode(mon, n, limit):
    count = Counter(mon)
    require(len(mon) <= limit and all(type(i) is int and 0 <= i < n and c <= 2
                                      for i, c in count.items()), "invalid reduced monomial")
    return sum(3**i * c for i, c in count.items())


def multiples(code, edge, powers):
    # In the vertex quotient each exponent is an element of Z/3.
    u, v = (powers[i] for i in edge)
    x, y = code // u % 3, code // v % 3
    yield code + u*(2 if x == 0 else -1)
    yield code + u*(1 if x < 2 else -2) + v*(1 if y < 2 else -2)
    yield code + v*(2 if y == 0 else -1)


def check_upper(w, n, edges):
    check_graph(w, n, edges)
    require(w["coefficient_degree"] == 7, "upper witness degree mismatch")
    powers = [3**i for i in range(n)]
    support = set()
    for edge, mon in w["terms"]:
        require(type(edge) is int and 0 <= edge < len(edges), "invalid edge index")
        for c in multiples(encode(mon, n, 7), edges[edge], powers):
            if c in support:
                support.remove(c)
            else:
                support.add(c)
    require(support == {0}, "the upper certificate does not sum to one")
    return len(w["terms"])


def check_lower(w, n, edges):
    check_graph(w, n, edges)
    require(w["coefficient_degree"] == 4, "lower witness degree mismatch")
    powers = [3**i for i in range(n)]
    support = {encode(mon, n, 6) for mon in w["values"]}
    require(0 in support and len(support) == len(w["values"]), "invalid dual functional")
    require(all(len(mon) % 3 == 0 for mon in w["values"]), "dual has a nonzero grade")
    checks = 0
    for d in range(5):
        for mon in combinations_with_replacement(range(n), d):
            if any(x == z for x, z in zip(mon, mon[2:])):
                continue
            code = sum(powers[i] for i in mon)
            for edge in edges:
                value = sum(c in support for c in multiples(code, edge, powers)) % 2
                require(value == 0, "dual fails on an edge-generator multiple")
                checks += 1
    # Degree five and six multipliers contribute only outside grade zero.
    return len(support), checks


def main(path):
    base = seed()
    next_edges = first_round(base)
    with tarfile.open(path, "r:*") as art:
        upper0 = read_json(art, "identification_artifacts/pair_5_18_upper.json")
        lower0 = read_json(art, "identification_artifacts/pair_5_18_lower4.json")
        upper1 = read_json(art, "controlled_join_artifacts/first_degree7.json")
    print("Upper certificate terms on Q and G1", check_upper(upper0, 24, base),
          check_upper(upper1, 28, next_edges))
    count, checks = check_lower(lower0, 24, base)
    print("Nonzero dual entries", count, "annihilated edge multiples", checks)


if __name__ == "__main__":
    check_trace()
    if len(sys.argv) > 1:
        main(Path(sys.argv[1]))
