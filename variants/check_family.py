"""Independent finite checks for the fixed-Q, fixed-B family. Standard library."""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parent
B = ("ab", "bb", "baa", "bab")
BASE = ("baaab", "baabb", "babbb", "baabab", "babbab")
OPTIONAL = ("babab", "bbbab", "baabaa", "babbaa")
SQUARE = tuple(x+y for x, y in product(B, repeat=2))
SMALL = (("a", "b"), ("b", "aa", "ab"), ("a", "ba", "bb"))
A = ("a", "b")
P0 = ("", "a", "b", "ba")
X = "aaba"
K = ("aa",) + B
NEG = ("",) + tuple(X+c+tail for c in A for tail in ("", "b"))
POS = K + (X,) + tuple(X+c+"b"+w for c in A for w in K)


def require(condition, description):
    if not condition:
        raise ValueError(description)


def table():
    raw = (ROOT.parent / "source" / "words.txt").read_bytes().replace(b"\r\n", b"\n")
    require(sha256(raw).hexdigest() == "656f261f3f2ee7405bc98bce3bc3d6d4c1956121d8171681b6075ed39113f399",
            "Original word table")
    return frozenset(w for row in raw.decode("ascii").splitlines() for w in row.split()[1:])


def signed_delta():
    """Expand F=Q(A-1) and compare with the proposed 16-minus-5 rewrite."""
    q = Counter(P0)
    q[X] -= 1
    q.update(X+c+"b"+w for c in A for w in P0)
    f = Counter()
    for w, n in q.items():
        f[w] -= n
        for c in A:
            f[w+c] += n
    require(+f == Counter(POS) and -f == Counter(NEG), "Wrong signed rewrite")
    require(len(set(POS)) == 16 and len(set(NEG)) == 5, "Repeated term in rewrite")
    return {w: c for w, c in f.items() if c}


def expansion(f, e):
    out = Counter({"": 1})
    for z in ("", *B, *e):
        for w, c in f.items():
            out[w+z] += c
    return out


def admissible(f):
    """Intersect all 65,536 candidate masks with each coefficient constraint."""
    require(len(set(SQUARE)) == 16 and set(BASE + OPTIONAL) <= set(SQUARE), "B squared")
    base = expansion(f, ())
    terms = defaultdict(list)
    for i, z in enumerate(SQUARE):
        for w, c in f.items():
            terms[w+z].append((1 << i, c))
    masks = list(range(1 << 16))
    for w in sorted(set(terms) | set(base), key=lambda w: (len(w), w)):
        line, constant = terms[w], base[w]
        masks = [mask for mask in masks
                 if constant + sum(c for bit, c in line if mask & bit) in (0, 1)]
    actual = {frozenset(z for i, z in enumerate(SQUARE) if mask & (1 << i)) for mask in masks}
    expected = {frozenset(BASE + v) for size in range(5) for v in combinations(OPTIONAL, size)}
    require(actual == expected and len(actual) == 16, "Admissible subsets of B squared")


def code_check(words):
    """Independent residual frontier, disallowing the empty residual."""
    require("" not in words and set("".join(words)) == set(A), "Alphabet")
    require(sum(1 << (15-len(w)) for w in words) == 1 << 15, "Kraft sum")
    seen = set()
    frontier = {v[len(u):] for u in words for v in words if u != v and v.startswith(u)}
    while frontier:
        require("" not in frontier, "Ambiguous concatenation")
        seen |= frontier
        step = {v[len(u):] for r in frontier for w in words
                for u, v in ((r, w), (w, r)) if v.startswith(u)}
        frontier = step-seen
    return len(seen)


def multiply(a, b):
    result = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return tuple(result)


@lru_cache(None)
def factor_pairs(r):
    """Fix the degrees first, then derive one coefficient from the other."""
    answers = set()
    n = len(r)-1
    for first_degree in range(n//2+1):
        second_degree = n-first_degree

        def search(a, b):
            k = len(a)
            if k > second_degree:
                x, y = a[:first_degree+1], b
                if x[-1] and y[-1] and multiply(x, y) == r:
                    answers.update(((x, y), (y, x)))
                return
            total = r[k] - sum(a[i]*b[k-i] for i in range(1, k))
            if total < 0:
                return
            for v in range(total+1) if k <= first_degree else (0,):
                if k == first_degree and v == 0:
                    continue
                p, q = a+(v,), b+(total-v,)
                if any(c > r[i] for i, c in enumerate(multiply(p[:first_degree+1], q))):
                    continue
                search(p, q)
        search((1,), (1,))
    return answers


def length_certificate(words, m, n):
    h = tuple(Counter(map(len, words))[i] for i in range(16))
    r = [1]
    for count in h[1:]:
        r.append(2*r[-1] - count)
    require(r.pop() == 0 and min(r[1:]) >= 2, "Full binary tree quotas")
    r = tuple(r)
    q = (1, 2, 1, 0, -1, 0, 2, 4, 2)
    s = (1, 0, 2, 2, 0, 3+m, 2+n)
    require(r == multiply(q, s), "Projection from source formula")
    expected = {((1,), r), (r, (1,))}
    t = None
    if m == n:
        t = [1]
        for c in r[1:-1]:
            t.append(c-t[-1])
        t = tuple(t)
        require(min(t) >= 1 and multiply((1, 1), t) == r, "Block quotas")
        require(multiply((1, -1, -2), t) == (1,)+tuple(-d for d in h[1:]),
                "Block tree leaf counts")
        expected.update((((1, 1), t), (t, (1, 1))))
    require(factor_pairs(r) == expected, "Unexpected nonnegative length factor pair")
    return h, r, t


def singleton(w, counts, h):
    """Construct a full binary prefix tree and check its coefficient identity."""
    ancestors = {w[:j] for j in range(len(w))}
    active, result, internal = [""], set(), set()
    for d in range(16):
        need = counts[d] if d < 15 else 0
        layer = set(active)
        take = layer & ancestors
        take.update(sorted(layer - take - {w})[:need-len(take)])
        require(len(take) == need, "Prefix quota")
        result.update(layer-take)
        internal.update(take)
        active = [s+c for s in sorted(take) for c in A]
    require(w in result and not active, "Missing prescribed word")
    require(tuple(Counter(map(len, result))[i] for i in range(16)) == h, "Singleton histogram")
    left = Counter([""]+[s+c for s in internal for c in A])
    require(left == Counter(list(result)+list(internal)), "Singleton coefficient identity")


@lru_cache(None)
def path(w, blocks):
    proper = set()
    while w:
        z = next((v for v in blocks if w.startswith(v)), None)
        if z is None:
            return None
        w = w[len(z):]
        proper.add(w)
    return frozenset(proper)


def can_complete(words, r, t):
    """The layer-filling criterion proved in the parent note."""
    for oriented in (words, tuple(w[::-1] for w in words)):
        for z in SMALL:
            quota = r if z == A else t
            if quota is None:
                continue
            chains = [path(w, z) for w in oriented]
            if any(c is None for c in chains):
                continue
            internal = set().union(*chains)
            if internal.intersection(oriented):
                continue
            if all(d < len(quota) and count <= quota[d]
                   for d, count in Counter(map(len, internal)).items()):
                return True
    return False


def main():
    original = table()
    f = signed_delta()
    admissible(f)
    print("Exactly 16 of 65,536 masks give a set")
    for z in OPTIONAL:
        require({w+z for w in NEG} <= original, "Terms to be removed")
        require(not {w+z for w in POS}.intersection(original), "Terms to be added")
        require(not any(z.endswith(y) for y in OPTIONAL if y != z), "Overlapping rewrites")
    rows = []
    for k in range(5):
        for chosen in combinations(OPTIONAL, k):
            formal = expansion(f, BASE+chosen)
            require(set(formal.values()) <= {0, 1}, "Non-characteristic expansion")
            words = frozenset(+formal)
            require(len(words) == 111+11*k, "Family size")
            if not k:
                require(words == original, "Source mismatch")
            residuals = code_check(words)
            m = sum(len(w) == 5 for w in chosen)
            n = k-m
            h, r, t = length_certificate(words, m, n)
            ordered = tuple(sorted(words, key=lambda w: (len(w), w)))
            for w in ordered:
                singleton(w, r, h)
            # Even the positive cases are classified anew, without the parent checker.
            bad = [pair for pair in combinations(ordered, 2) if not can_complete(pair, r, t)]
            if m != n:
                obstruction = ("aa", "aababaa")
            elif n:
                z = next(w for w in chosen if len(w) == 6)
                obstruction = ("aa", "aabaabbaa"+z)
            else:
                obstruction = ("aa", "aabb", "abbaa")
            require(set(obstruction) <= words and not can_complete(obstruction, r, t),
                    "Claimed obstruction is missing or feasible")
            require(bool(bad) == bool(k), "Threshold")
            require(len(bad) == ((12+9*n) if m != n else 4*n), "Pair count")
            rows.append(dict(extra=chosen, m=m, n=n, size=len(words), H=h, R=r, T=t,
                             residuals=residuals, obstruction=obstruction, bad_pairs=bad))
            print(f"{m} {n} | {len(words):3} words | {len(bad):2} obstructed pairs |",
                  chosen, "->", obstruction)
    expected = json.loads((ROOT / "cases.json").read_text(encoding="utf-8"))
    require(json.loads(json.dumps(rows)) == expected, "Recorded cases differ")
    print("PASS: all 16 word sets, all singleton certificates, all pairs and all length splits")


if __name__ == "__main__":
    main()
