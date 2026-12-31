"""Construct and check positive completions with Li's binary length profile."""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from math import comb, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TABLE_SHA256 = "656f261f3f2ee7405bc98bce3bc3d6d4c1956121d8171681b6075ed39113f399"
H = (0, 0, 1, 0, 7, 5, 2, 7, 10, 7, 8, 10, 4, 18, 24, 8)
R = (1, 2, 3, 6, 5, 5, 8, 9, 8, 9, 10, 10, 16, 14, 4)
T = (1, 1, 2, 4, 1, 4, 4, 5, 3, 6, 4, 6, 10, 4)
TRIPLE = ("aa", "aabb", "abbaa")
A, X, Y = ("a", "b"), ("b", "aa", "ab"), ("a", "ba", "bb")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def table():
    raw = (ROOT / "source" / "words.txt").read_bytes().replace(b"\r\n", b"\n")
    require(sha256(raw).hexdigest() == TABLE_SHA256, "Unexpected witness bytes")
    result = []
    for line in raw.decode("ascii").splitlines():
        length, *row = line.split()
        require(all(len(w) == int(length) and set(w) <= set(A) for w in row), "Invalid row")
        result.extend(row)
    require(len(set(result)) == len(result) == 111, "Duplicate or missing words")
    require(histogram(result) == H, "Wrong histogram")
    return tuple(result)


def histogram(words):
    counts = Counter(map(len, words))
    return tuple(counts[d] for d in range(max(counts) + 1))


def product(u, v):
    c = [0] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            c[i+j] += a*b
    return tuple(c)


def length_pairs(target=R):
    """Enumerate nonnegative coefficient pairs without a polynomial library."""
    level = [((1,), (1,))]
    sizes = [1]
    for d in range(1, len(target)):
        new = []
        for u, v in level:
            residual = target[d] - sum(u[i]*v[d-i] for i in range(1, d))
            for a in range(residual + 1):
                x, y = u + (a,), v + (residual-a,)
                uv = product(x, y)
                if all(c <= (target[i] if i < len(target) else 0)
                       for i, c in enumerate(uv)):
                    new.append((x, y))
        level = new
        sizes.append(len(level))

    def trim(u):
        return u[:max(i for i, c in enumerate(u) if c)+1]
    return [(trim(u), trim(v)) for u, v in level], sizes


def is_code(words):
    """Sardinas-Patterson reachability, returning a Boolean and residual count."""
    seen = {v[len(u):] for u in words for v in words if u != v and v.startswith(u)}
    queue = list(seen)
    while queue:
        r = queue.pop()
        for w in words:
            if r == w:
                return False, len(seen)
            for x, y in ((r, w), (w, r)):
                if y.startswith(x) and y[len(x):] not in seen:
                    queue.append(y[len(x):])
                    seen.add(y[len(x):])
    return True, len(seen)


def reflected(words):
    return tuple(w[::-1] for w in words)


@dataclass(frozen=True)
class Completion:
    leaves: tuple[str, ...]
    p: tuple[str, ...]
    s: tuple[str, ...]

    def reverse(self):
        return Completion(reflected(self.leaves), reflected(self.s), reflected(self.p))

    def check(self, prescribed, fixed=True):
        """Check the actual noncommutative identity by expanding every term."""
        for part in (self.leaves, self.p, self.s):
            require(len(set(part)) == len(part), "Repeated word")
            require(all(set(w) <= set(A) for w in part), "Outside binary alphabet")
        require("" not in self.leaves and "" in self.s and "" in self.p, "Constant term")
        require(set(prescribed) <= set(self.leaves), "Missing prescription")
        if fixed:
            require(histogram(self.leaves) == H, "Profile mismatch")
        residual = Counter({"": 1})
        residual.subtract(self.leaves)
        for p in self.p:
            for s in self.s:
                residual[p + s] -= 1
                residual[p + "a" + s] += 1
                residual[p + "b" + s] += 1
        require(not any(residual.values()), "Failed 1-D = P(1-a-b)S")


@lru_cache(None)
def proper_suffixes(word, symbols):
    """All proper suffixes at block boundaries, or None if parsing fails."""
    result = []
    while word:
        block = next((x for x in symbols if word.startswith(x)), None)
        if block is None:
            return None
        word = word[len(block):]
        result.append(word)
    return frozenset(result)


def forced_nodes(words, symbols, counts):
    """Determine forced internal vertices. Sufficiency is proved in README."""
    forced = {""}
    if "" in words or any(n > (H[d] if d < len(H) else 0)
                          for d, n in Counter(map(len, words)).items()):
        return None
    for word in words:
        suffixes = proper_suffixes(word, symbols)
        if suffixes is None:
            return None
        forced.update(suffixes)
    if forced.intersection(words):
        return None
    for d, n in Counter(map(len, forced)).items():
        if d >= len(counts) or counts[d] < n:
            return None
    return forced


def tree(words, symbols=A, flip=False):
    """Return a concrete completion in one orientation, or None."""
    counts = R if symbols == A else T
    if flip:
        words = reflected(words)
    forced = forced_nodes(words, symbols, counts)
    if forced is None:
        return None
    leaves = set(words)
    active, finished, inner = {""}, [], []
    for d in range(len(H)):
        row = {s for s in active if len(s) == d}
        active -= row
        chosen = row & forced
        need = (counts[d] if d < len(counts) else 0) - len(chosen)
        chosen.update(sorted(row - forced - leaves)[:need])
        require(len(chosen) == (counts[d] if d < len(counts) else 0), "Insufficient places")
        finished.extend(sorted(row - chosen))
        inner.extend(sorted(chosen))
        active.update(x + s for s in chosen for x in symbols)
    require(not active, "Unfinished tree")
    p = {A: ("",), X: ("", "a"), Y: ("", "b")}[symbols]
    answer = Completion(tuple(finished), p, tuple(inner))
    return answer.reverse() if flip else answer


def pair_tree(u, v):
    """The three cases of the hand proof. Inputs satisfy len(u) <= len(v)."""
    if not v.startswith(u):
        return "prefix", tree((u, v), A, flip=True)
    if not v.endswith(u):
        return "suffix", tree((u, v), A)
    return "block", tree((u, v), Y, flip=True)


def free_profile():
    """An explicit positive completion of the triple when the histogram is free."""
    base = ("aa", "ab", "bb", "baa", "bab")
    p = ("", "a", "b", "ba")
    s = ("", "bb", "baa")
    leaves = sorted({""} | {x + y for x in base for y in s})
    return Completion(tuple(w for w in leaves if w not in s), p, s)


def tree_count():
    """Number of full X-trees for one fixed orientation and letter choice."""
    available = (1,) + product(T, (0, 1, 2))[1:]
    require(tuple(a - (T[i] if i < len(T) else 0)
                  for i, a in enumerate(available)) == H, "Leaf count")
    return prod(comb(a, n) for a, n in zip(available, T))
