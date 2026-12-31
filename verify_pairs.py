"""Check exported certificates independently. Does not import the generator."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys


def verifier(path):
    source = Path(__file__).resolve().parent / "source" / "words.txt"
    words = [w for line in source.read_text(encoding="ascii").splitlines() for w in line.split()[1:]]
    if len(words) != 111 or len(set(words)) != 111:
        raise ValueError("Wrong source table")
    hist = Counter(map(len, words))
    remaining = set(combinations(words, 2))
    with open(path, encoding="ascii") as records:
        for i, line in enumerate(records, 1):
            row = json.loads(line)
            pair = tuple(row["pair"])
            remaining.remove(pair)
            p, s, d = (row[k] for k in ("P", "S", "D"))
            for group in (p, s, d):
                if (not isinstance(group, list) or len(group) != len(set(group)) or
                        not all(isinstance(w, str) and set(w) <= {"a", "b"} for w in group)):
                    raise ValueError(f"Bad language at record {i}")
            if "" not in p or "" not in s or "" in d:
                raise ValueError(f"Bad constants at record {i}")
            if not set(pair) <= set(d) or Counter(map(len, d)) != hist:
                raise ValueError(f"Prescription or histogram mismatch at record {i}")
            # Compare positive multisets, without any cancellation routine.
            left = Counter(x + a + y for x in p for a in ("a", "b") for y in s)
            left[""] += 1
            right = Counter(x + y for x in p for y in s)
            right.update(d)
            if left != right:
                raise ValueError(f"Noncommutative identity failed at record {i}")
    if remaining:
        raise ValueError(f"Missing {len(remaining)} pairs")
    print("PASS: all 6,105 distinct pairs, histograms and coefficient identities")


if __name__ == "__main__":
    verifier(sys.argv[1])
