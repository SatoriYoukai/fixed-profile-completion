# The fixed-profile minimum in Lean 4

[Profile.lean](Profile.lean) proves that **three is the minimum** over
subsets of [the specified 111-word table](../source/words.txt). The same
three words also occur together in a positive 13-word code when the
histogram can change.

## Reproduce the proof

Use Lean **4.33.1** as pinned in [lean-toolchain](lean-toolchain). From
this directory run

```sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v Profile
```

The proof imports only Lean's bundled `Init` and local modules. Once
the toolchain is installed the checks work offline. The last command
replays all declarations, including imports, into an empty environment
using Lean's own kernel. [Audit.lean](Audit.lean) prints the definitions,
theorem statements and axiom dependencies. All seven listed theorems
use only `propext` and `Quot.sound`. The finite computations use kernel
reduction. There are no custom axioms, proof holes, native decisions or
calls to Python in the Lean proof.

## Statements

```lean
theorem minimum_three :
    (∃ xs, Prescribed xs ∧ xs.length = 3 ∧ ¬ Completable xs) ∧
    (∀ xs, Prescribed xs → xs.length < 3 → Completable xs)
```

In the `Profile` namespace, words are lists of Boolean letters with
`a = false` and `b = true`. A prescribed subset is a duplicate-free
list of entries from the literal source table. [HasProfile](Profile/Counting.lean)
uses a duplicate-free enumeration of the **whole** completion and checks
the count at every natural length. The prescribed histogram is zero
beyond 15. The theorem `source_profile` checks this histogram against the
literal table.

[Completable](Profile/Certificate.lean) requires a finite maximal code
containing the prescribed words, with that histogram, and a unique
decomposition of every binary word as `s ++ x ++ p`. Here `s ∈ S`,
`x ∈ D*` and `p ∈ P`. The middle component is a word. Unique decoding
of sequences of codewords is an independent part of the code definition.
Maximality quantifies over every code extension on the binary alphabet.

- [triple_no_bijection](Profile/Triple.lean) rules out the concatenation
  bijection for any code with this histogram containing `aa`, `aabb`
  and `abbaa`. The factors may be infinite. Even maximality of the
  candidate code is unnecessary for this direction.
- [every_pair and up_to_two](Profile.lean) give positive completions
  with **finite** factors for every pair, singleton and the empty set.
- [unrestricted_example](Profile.lean) verifies the 13-word construction
  of the note, including maximality and factorization.

## How the proof works

[Counting](Profile/Counting.lean) and [Decomposition](Profile/Decomposition.lean)
count words by removing the first codeword from a nonempty middle parse.
An empty middle leaves just a pair of end pieces. This gives the
length convolution of the two factors through degree 15. [Search](Profile/Search.lean)
splits a residual coefficient between the factors in every possible
way, discarding branches only when a known coefficient would be exceeded.
It proves a short implication. Either there is no length-two word in
`S`, or `P` has at most one letter and no words of length two or three.
[Triple](Profile/Triple.lean) uses the probes `bb`, `abb` and `a` to
contradict both alternatives.

For the positive direction [Shapes](Profile/Shapes.lean) generates
all labels from a full tree shape. [Blocks](Profile/Blocks.lean) first
reads a complete prefix code from the left, then reads the resulting
blocks from the right. It proves that the scans give a unique
decomposition with an explicit parse, and proves the reversal rule.
[Maximal](Profile/Maximal.lean) proves maximality by counting what would
happen if an extension word were inserted between the parses of two
halves of a marked word.

[Data](Profile/Data.lean) contains 34 explicit tree shapes. Each shape
has one orientation and produces one completion. [Cover](Profile/Cover.lean)
checks pointers to occurrences of the source words in the generated leaf
lists. Each word receives a bit mask of verified occurrences. A common
bit for two words gives a single completion containing both. The checks
cover every ordered pair, including repeated words, hence all 6,105
distinct unordered pairs. No optimality is claimed for the size of this
covering family.

## Scope and credit

The Lean development proves the minimum independently of the Python
checker. The full classification of length factors and orientations,
the general tree-filling criterion, the enumeration of 957 obstructed
triples, their minimum combined length, the comparison with the
four-word obstruction, and the Python programs themselves remain
outside this formalization. The upstream project proves separately that
the 111-word table is a maximal code.

[Definitions.lean](Schutzenberger/Definitions.lean),
[Bijection.lean](Schutzenberger/Bijection.lean) and
[Witness.lean](Schutzenberger/Witness.lean) are reproduced from
[Siyuan Li's binary counterexample, commit 23a1171](https://github.com/SatoriYoukai/schutzenberger-counterexample/tree/23a117132fbbf41099a13ebc510beecc0a87f773/lean/Schutzenberger)
under [its MIT license](Schutzenberger/LICENSE). AI agents developed
the fixed-profile Lean proofs, found the covering family, generated and
checked the certificates, and wrote this documentation. These checks
do not constitute human peer review.
