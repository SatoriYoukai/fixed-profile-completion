"""Run the finite certificates. Python 3.10+ without dependencies."""
import argparse
from collections import Counter
from itertools import combinations
import json
from math import comb

from completion import (
    A, H, R, T, X, Y, TRIPLE, forced_nodes, free_profile, is_code, length_pairs,
    pair_tree, product, reflected, require, table, tree, tree_count,
)


def all_pairs(words, file=None):
    counts = Counter()
    exceptions = []
    for u, v in combinations(words, 2):
        kind, result = pair_tree(u, v)
        require(result is not None, f"No tree for {u}, {v}")
        result.check((u, v))
        if file:
            print(json.dumps(dict(pair=[u, v], P=result.p, S=result.s, D=result.leaves),
                             separators=(",", ":")), file=file)
        counts[kind] += 1
        if kind == "block":
            exceptions.append((u, v))
    require(sum(counts.values()) == comb(111, 2), "Pair coverage")
    print("Pair certificates verified:", dict(counts), "total", sum(counts.values()))
    print("Exceptional pairs:", exceptions)


def feasible(words):
    for w in (words, reflected(words)):
        for symbols, counts in ((A, R), (X, T), (Y, T)):
            if forced_nodes(w, symbols, counts) is not None:
                return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", metavar="PATH", help="write all 6,105 pair witnesses as JSON Lines")
    parser.add_argument("--all-triples", action="store_true", help="also count obstructed triples")
    args = parser.parse_args()
    words = table()
    ud, size = is_code(words)
    require(ud and set(TRIPLE) <= set(words), "Code test or membership failed")
    require(sum(1 << (15 - len(w)) for w in words) == 1 << 15, "Kraft equality")
    print("Source: 111 distinct words, exact Kraft sum 1, nonempty residuals", size)
    require(product((1, -2), R) == (1,) + tuple(-x for x in H[1:]), "Profile quotient")
    pairs, counts = length_pairs()
    require(len(pairs) == 4 and set(pairs) == {((1,), R), (R, (1,)),
                                               ((1, 1), T), (T, (1, 1))}, "Factor list")
    require(all(product(u, v) == R for u, v in pairs), "Nonmultiplying factors")
    print("Ordered length pairs: 4. Surviving prefixes:", counts)
    print("Full X-trees in a fixed orientation and letter choice:", tree_count())
    for flip in (False, True):
        for symbols in (A, X, Y):
            require(tree(TRIPLE, symbols, flip) is None, "Triple has a fixed-profile tree")
    print("Triple excluded in all six cases:", TRIPLE)
    free = free_profile()
    free.check(TRIPLE, fixed=False)
    require(len(free.leaves) == 13 and is_code(free.leaves)[0], "Free completion")
    print("Free-profile positive completion:", " ".join(free.leaves))
    if args.export:
        with open(args.export, "x", encoding="ascii", newline="\n") as file:
            all_pairs(words, file)
    else:
        all_pairs(words)
    if args.all_triples:
        failed = [w for w in combinations(words, 3) if not feasible(w)]
        shortest = min(sum(map(len, w)) for w in failed)
        print("Obstructed triples:", len(failed), "of", comb(111, 3))
        print("Minimum combined length:", shortest,
              [w for w in failed if sum(map(len, w)) == shortest])
    print("PASS")


if __name__ == "__main__":
    main()
