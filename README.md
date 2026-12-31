# Three prescribed words with a fixed length profile

Fix the binary alphabet and the number of words at **each length** of [Siyuan Li's 111-word code](https://github.com/SatoriYoukai/schutzenberger-counterexample/blob/23a117132fbbf41099a13ebc510beecc0a87f773/words.txt). Prescribe a subset of that table and allow every other word to change. How few prescribed words can rule out every positive completion with those counts?

**The answer is three.** The words $\lbrace aa,aabb,abbaa\rbrace$ suffice. Each of the 6,105 pairs in the table has its own positive completion with exactly the required counts. A full enumeration finds 957 obstructed triples among 221,815 triples.

The fixed counts matter. The same three words have an explicit **13-word** positive completion when the counts are free. The [AI Math report on four prescribed words](https://github.com/egilburg/aimath/tree/85f3b3bd32389a9bccf05c3656161a92350e839c/four_word_positive_code_completion) (r3, §2, Theorem 1) allows the completed code's length profile to vary. Its four words $\lbrace aa,aaba,abab,babab\rbrace$ obstruct positive completion even with that freedom. The two thresholds concern different questions.

[A separate extension](variants/README.md) keeps the signed construction's left factor fixed and varies a subset of 16 possible terms on the right. Exactly 16 choices give word sets. The other 15 have minimum **two** when each is tested against its own length profile. This extension has a mathematical argument and independent Python checks. The Lean proof below concerns the original table.

## Run the checks

The [Lean 4.33.1 proof](lean/README.md) establishes the exact minimum of three and verifies the 13-word example. It allows arbitrary factors in the obstruction and constructs finite factors for every pair. The proof uses only Lean's bundled `Init` and local modules.

```sh
cd lean
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v Profile
cd ..
```

For the separate Python checks, Python 3.10 or newer is sufficient. No additional packages or network access are required.

```sh
python check.py --all-triples
```

The program checks the source table, enumerates the possible length factors, rules out the displayed triple, constructs and expands each pair certificate, and counts the triples. Omit `--all-triples` to skip the last count. For an audit independent of the construction code, export every pair and its three finite languages to a new file, about 18 MB.

```sh
python check.py --export pairs.jsonl
python verify_pairs.py pairs.jsonl
```

The second checker reads the original table and tests coverage and the word-by-word identity. It does not import the tree constructor. Each record lists the prescribed pair, the full completion $D$, and the factors $P,S$. An empty string represents the empty word.

## What is being completed?

Write $A=\lbrace a,b\rbrace$ and $\varepsilon$ for the empty word. A code is a set of nonempty words for which different sequences of words have different concatenations. A positive completion of $U$ is a finite maximal code $D\supseteq U$ admitting languages $S,P$ such that the map

$$S\times D^{\ast}\times P\longrightarrow A^{\ast},\qquad(s,x,p)\longmapsto sxp$$

is bijective. We can even allow infinite $S,P$ initially. Here $U$ is drawn from the particular table $C$ and the length histogram of $D$ must equal that of $C$. In increasing order of length from 0 to 15 this histogram is

$$H=(0,0,1,0,7,5,2,7,10,7,8,10,4,18,24,8).$$

Thus every chosen subset has a completion with this histogram if positivity is dropped, namely $C$. The checker verifies unique decipherability of $C$ by residual closure and its exact Kraft sum $1$. These imply maximality. Indeed for a finite uniquely decipherable code with longest word $m$ and Kraft sum $K$, all concatenations of $n$ codewords have total weight $K^n\le mn+1$, by grouping distinct strings by length. Adding one word to a code of sum $1$ would violate this bound.

## Which positive completions can have this histogram?

View languages as characteristic series in the noncommuting letters $a,b$, and write $1$ for $\varepsilon$. The bijection forces both factors to contain $\varepsilon$ and gives

$$
(1-A)^{-1}=S(1-D)^{-1}P,\qquad 1-D=P(1-A)S.
$$

Inverses exist coefficient by coefficient because the constant terms are $1$. Conversely, the second equality implies the first. Its right side counts decompositions, including the sequence of words of $D$. Every coefficient is $1$, so it also implies unique decipherability. The fixed histogram gives Kraft sum $1$.

Send both letters to $t$ and denote the images of $P,S$ by $U(t),V(t)$. Comparing lengths gives

$$
UV=R=\frac{1-\sum_j H_jt^j}{1-2t},
$$

$$
R=(1,2,3,6,5,5,8,9,8,9,10,10,16,14,4).
$$

Polynomial lists here begin with the constant coefficient. Since $U_0=V_0=1$ and the coefficients are nonnegative, $U_j,V_j\le R_j$. The two languages must therefore be finite.

There are exactly four ordered possibilities,

$$
(1,R),\quad(R,1),\quad(1+t,T),\quad(T,1+t),
$$

$$
T=(1,1,2,4,1,4,4,5,3,6,4,6,10,4).
$$

[Evaluating the length polynomial at four](evaluation.md) gives a short proof of this list by hand. The Python checker uses an exhaustive search instead.

The search starts with the two constant terms. At step $j$, split $R_j-\sum_{0\lt i\lt j}U_iV_{j-i}$ in all ways as $U_j+V_j$ with both entries nonnegative. Discard a branch whenever the partial product already exceeds $R$ at any degree, including degrees above 14. No later coefficient can undo such an excess. The counts of surviving partial pairs from step 0 through step 14 are

$$1,3,11,25,35,68,148,112,68,32,12,10,4,4,4.$$

The four displayed products attain equality. One can also obtain the same list from [Li's length-polynomial calculation, §5](https://github.com/SatoriYoukai/schutzenberger-counterexample/blob/23a117132fbbf41099a13ebc510beecc0a87f773/proof/N3B_v1_binary_code.md).

Reversing all words swaps the two length factors. We can therefore assume $P$ is $\lbrace \varepsilon\rbrace$, $\lbrace \varepsilon,a\rbrace$ or $\lbrace \varepsilon,b\rbrace$. In these three cases $P(1-A)=1-Z$, where respectively

$$
Z=A,\qquad X=\lbrace b,aa,ab\rbrace,\qquad Y=\lbrace a,ba,bb\rbrace.
$$

Each choice of $Z$ is a prefix code. The equation becomes $D=1-S+ZS$. Every nonempty $s\in S$ must be $zs'$ with $z\in Z,s'\in S$, or the coefficient at $s$ would be negative. This representation is unique. Peeling off the leftmost block leads to the root $\varepsilon$. Thus $S$ is the internal set of a full tree whose children of $s$ are all the $zs$. The leaves are exactly $D$. This is a suffix tree over the **blocks** in $Z$.

Conversely any such full tree gives the identity by expansion. In the binary tree case the internal counts by binary length are $R$. For $X$ or $Y$ they are $T$. The number of available nodes at length $j\gt 0$ is $2R_{j-1}$ or $T_{j-1}+2T_{j-2}$, respectively, with missing entries zero. Subtracting the required internal count gives $H_j$ in both cases. For one fixed orientation and the fixed alphabet $X$ alone, the product of the numbers of possible choices is

$$
\prod_{j=1}^{13}\binom{T_{j-1}+2T_{j-2}}{T_j}
=511751607418750270860288000.
$$

This classifies all positive completions with the profile. There are six cases before possible overlaps, given by three block alphabets and two orientations.

## Three words suffice

In the original orientation, $abbaa=abb\cdot aa$. The block string $abb$ belongs to all three block monoids, since $abb=ab\cdot b=a\cdot bb$. The word $aa$ belongs to all three as well. Hence $aa$ is a proper block suffix of $abbaa$, and both cannot be leaves.

In the reversed orientation the words include $aa$ and $bbaa=bb\cdot aa$. Again $bb$ belongs to all three block monoids. This excludes the remaining cases.

## Why every pair works

A general tree-filling rule is useful. Parse the required words into blocks. Mark each required word as a leaf and each proper block suffix as an internal node. Reject a failed parse, a leaf marked internal, or a layer exceeding its quota of leaves or internal nodes. Otherwise fill the layers in increasing binary length. The parent of every required nonroot node has already been marked internal, so every required node is available. After taking the required internal nodes, fill the remaining internal quota arbitrarily while avoiding required leaves. The number available is exactly the sum of the two quotas. This proves sufficiency as well as necessity.

The capacity argument has classical antecedents. Reverse the **order of blocks**, keep each block intact and use its binary length as its cost. Without prescribed words, the full prefix-tree profile criterion and the interpretation of the internal counts are [Karp's Theorem 2 and Corollary 2.2 (1961), p. 31](https://doi.org/10.1109/TIT.1961.1057615). For a nonempty prescription that passes the checks, remove the marked internal nodes and required leaves. The unmarked children of marked internal nodes form a prefix-free root set for the remaining forest. Subtract the marked counts from the two quotas at each cost. The remaining quotas meet the forest capacity bound with equality, since each available node must be internal or a leaf. Level filling is thus also an application of the construction in [Golin, Mathieu and Young, §2.4, Fig. 2.3 and proof of Theorem 2.8 (arXiv v2)](https://arxiv.org/pdf/cs/0205048v2#page=10). Here we use that construction after deriving the possible block alphabets and orientations from the positive factorization problem.

Take two words $u,v$ from the table with $|u|\le |v|$. If $u$ is not a prefix of $v$, a binary prefix tree works. If $u$ is not a suffix of $v$, a binary suffix tree works. Indeed the root is shared, at most two internal nodes are forced at each other layer, and $R_j\ge 2$ for $1\le j\le14$. The required leaves already obey $H$ because both words come from $C$.

Only 12 pairs have $u$ at both ends of $v$. Eleven have $u=aa$ and the following longer words.

```text
aababaa       aabaabaabaa   aabaababbaa   aabaabbbbaa
aababbaabaa   aababbabbaa   aababbbbbaa   aabaabbaabaa
aabaabbabbaa  aababbbaabaa  aababbbabbaa
```

Reverse both words and use $Y$. Each longer word now ends in $abaa$, so its last two blocks are $ba,a$ regardless of whether the first letter of that ending was consumed by a previous block. The shorter word has blocks $a,a$. Neither is a block suffix of the other. Every proper block suffix of the shorter word is already forced by the longer word.

For the last pair, $abbab,abbabbab$, the reversed block lists are $(ba,bb,a)$ and $(ba,bb,a,bb,a)$. Again the two words are incomparable by block suffix and the shorter word's proper block suffixes are shared. In all 12 cases at most one internal node is forced per layer. The longer words have length at most 12 and $T_j\ge1$ for $0\le j\le13$. The tree-filling rule applies. Reversing back preserves positivity and all lengths.

This proves the minimum of three **among subsets of the given table**. For the separate count of 957, the program applies the same necessary and sufficient test to every triple in all orientations. Exactly three obstructed triples attain the minimum combined length of 11,

$$
\lbrace aa,aaab,abbaa\rbrace,\quad\lbrace aa,aaab,bbbaa\rbrace,\quad\lbrace aa,aabb,abbaa\rbrace.
$$

## What happens when the counts can change?

Use the complete prefix code $B=\lbrace aa,ab,bb,baa,bab\rbrace$ and put
$P=\lbrace \varepsilon,a,b,ba\rbrace$, $S=\lbrace \varepsilon,bb,baa\rbrace$. Take

$$
D=(B\setminus\lbrace bb,baa\rbrace)\cup B\lbrace bb,baa\rbrace.
$$

Direct expansion gives $1-B=P(1-A)$ and $1-D=(1-B)S$. The 13 words have counts $2,1,3,5,2$ at lengths $2$ through $6$, so Kraft equality gives maximality. They include $aa$, $aa\cdot bb$ and $ab\cdot baa$. This short construction alone shows why the unrestricted four-word threshold is compatible with our result.

The four words in the AI Math report also give an inclusion-minimal obstruction for this fixed profile. Every three of them fit a binary prefix or suffix tree by the same quota rule. The [report's verification map](https://github.com/egilburg/aimath/blob/cc8bc2acb329984d563a93e91ade985a69b3c936/four_word_positive_code_completion/verification/CLAIM_MAP.md) identifies the external small-code theorem used for its unrestricted lower bound. The proof here needs no such lower bound.

## Provenance and limits

This note grew out of choosing length-matched controls for a neural learning experiment. The source table comes from Siyuan Li's [binary counterexample](https://github.com/SatoriYoukai/schutzenberger-counterexample/tree/23a117132fbbf41099a13ebc510beecc0a87f773), preserved under [its MIT license](source/LICENSE). The prefix and suffix constructions are classical. See [De Felice, *On a complete set of operations for factorizing codes* (2006), §§2.2 and 2.5](https://www.numdam.org/article/ITA_2006__40_1_29_0.pdf).

AI agents derived the fixed-profile classification and certificates, wrote this note and the code, developed the Lean proofs and performed the computational cross-checks. The source table and prior results retain their own authorship. This note makes no priority claim. The [Lean proof](lean/Profile.lean) uses a separate family of 34 trees to cover every pair. The full classification, the general tree-filling criterion, the count of 957 obstructed triples and the Python programs remain outside that proof. The work has not undergone human peer review. No neural prediction enters the proof.
