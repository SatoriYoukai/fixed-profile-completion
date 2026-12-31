# When three prescribed words become two

A [fixed length profile](../README.md) can make a very small subset rule out every positive completion. Is the three-word threshold of Li's table stable under changes to the construction?

**One additional term is enough to lower the threshold to two.** Within the family below there are exactly 16 admissible choices. The original choice is the only one of threshold three. The other 15 have threshold two for two different reasons. Sometimes the length profile rules out every nontrivial split of the positive factors. Sometimes those splits survive but their trees cannot accommodate two specific words together.

The threshold always refers to subsets of the particular completed table being examined. A competitor must keep the binary alphabet and **that table's own count at every length**. We allow it to replace every unprescribed word. This is a statement about a narrow family and these constraints. In particular none of the 16 full tables is itself positively factorizable, since it would then complete every one of its own subsets. The calculation gives no two-word obstruction to unrestricted positive completion.

## What varies

Use [Li's notation and construction, §§1–2](https://github.com/SatoriYoukai/schutzenberger-counterexample/blob/23a117132fbbf41099a13ebc510beecc0a87f773/proof/N3B_v1_binary_code.md). Identify languages with characteristic polynomials, with $1$ denoting the empty word. Hold the following data fixed.

$$
A=a+b,\qquad B=ab+bb+baa+bab,\qquad x=aaba,
$$

$$
P_0=1+a+b+ba,\qquad Q=P_0-x+xAbP_0.
$$

Vary $E$ over all subsets of $B^2$ and form

$$D_E=1-Q(1-A)(1+B+E).$$

Of the $2^{16}$ possibilities, exactly those with $E=E_0\cup L$ have only coefficients zero and one, where

$$
E_0=\lbrace baaab,baabb,babbb,baabab,babbab\rbrace,
$$

$$
L\subseteq\lbrace babab,bbbab,baabaa,babbaa\rbrace.
$$

Let $m$ count the five-letter words in $L$, and $n$ the six-letter words. There are nine profiles. Each table in the row below has $111+11(m+n)$ words and maximum length 15.

| $m$ | $n$ | Tables | Words per table | Ordered length splits | Obstructed pairs per table | Minimum |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 111 | 4 | 0 | 3 |
| 0 | 1 | 2 | 122 | 2 | 21 | 2 |
| 0 | 2 | 1 | 133 | 2 | 30 | 2 |
| 1 | 0 | 2 | 122 | 2 | 12 | 2 |
| 1 | 1 | 4 | 133 | 4 | 4 | 2 |
| 1 | 2 | 2 | 144 | 2 | 30 | 2 |
| 2 | 0 | 1 | 133 | 2 | 12 | 2 |
| 2 | 1 | 2 | 144 | 2 | 21 | 2 |
| 2 | 2 | 1 | 155 | 4 | 8 | 2 |

## Why exactly 16 tables?

Write $e_w$ for the zero-or-one coefficient of $w$ in $E$. Put $K=aa+B$. Direct expansion gives

$$F=Q(A-1)=\big(K+x+xAbK\big)-\big(1+xA+xAb\big).$$

The two parenthesized supports have 16 and 5 distinct terms respectively. In $D_E=1+F(1+B+E)$ the following twelve coefficients force the five mandatory and seven forbidden choices. Read the last three rows after the preceding rows.

| Word | Coefficient | Forced choice |
|---|---|---|
| aabaaab | $-1+e_{baaab}$ | $e_{baaab}=1$ |
| aabaabb | $-1+e_{baabb}$ | $e_{baabb}=1$ |
| aababbb | $-1+e_{babbb}$ | $e_{babbb}=1$ |
| aabaaabab | $-e_{abab}$ | $e_{abab}=0$ |
| aabaaabbb | $-e_{abbb}$ | $e_{abbb}=0$ |
| aabaabbbb | $-e_{bbbb}$ | $e_{bbbb}=0$ |
| aabaaabbaa | $-e_{abbaa}$ | $e_{abbaa}=0$ |
| aabaaabbab | $-e_{abbab}$ | $e_{abbab}=0$ |
| aabaabbbaa | $-e_{bbbaa}$ | $e_{bbbaa}=0$ |
| aabaabab | $-1+e_{baabab}+e_{abab}$ | $e_{baabab}=1$ |
| aabaabbab | $e_{abbab}-e_{bbab}$ | $e_{bbab}=0$ |
| aababbab | $-1+e_{babbab}+e_{bbab}$ | $e_{babbab}=1$ |

For sufficiency start from the [original table](../source/words.txt). An optional term $z$ changes it by $Fz$. Checking the table shows that all five negative terms of $Fz$ are present and all sixteen positive terms are absent. The four optional words are pairwise incomparable by suffix, so none of these changes overlap. Each operation replaces five words by sixteen and leaves the other words alone.

Substituting $a=b=1/2$ gives Kraft sum one. The checker verifies unique decipherability by residual closure for all 16 tables. Alternatively, [Li's signed-factor argument, §3](https://github.com/SatoriYoukai/schutzenberger-counterexample/blob/23a117132fbbf41099a13ebc510beecc0a87f773/proof/N3B_v1_binary_code.md) applies directly. The signed identity covers every word by two finite supports around a concatenation from $D_E$. At Kraft sum one, a collision would force a forbidden block in shortest lexicographic representatives and make the total weight of distinct concatenations finite, contradicting that coverage. As in the parent note, Kraft equality then gives maximality.

## The nine length calculations

For any competing positive completion let $U,V$ be the length projections of its two nonnegative factors, and let $h_j$ be its prescribed counts. The required product is

$$
UV=R_{m,n}=\frac{1-\sum_j h_jt^j}{1-2t}=q(t)s_{m,n}(t),
$$

$$
q(t)=1+2t+t^2-t^4+2t^6+4t^7+2t^8,
$$

$$
s_{m,n}(t)=1+2t^2+2t^3+(3+m)t^5+(2+n)t^6.
$$

As in the parent note, both constant terms are one. Nonnegativity forces both factors to be finite even if arbitrary languages were allowed. Evaluating at $-1$ shows that $1+t$ divides this product exactly when $m=n$. Divisibility alone does not classify the other splits.

The following exhaustive check gives the full list. In every row the product has degree 14. For each $i=0,\ldots,7$, set the degrees of $U,V$ to $i,14-i$. Start with their constant terms and proceed up through degree $14-i$. At degree $j$, divide

$$
(R_{m,n})_j-\sum_{0\lt k\lt j}U_kV_{j-k}
$$

in all nonnegative ways between $U_j,V_j$, forcing $U_j=0$ past degree $i$. Reject a partial product that exceeds a required coefficient. Retain only exact products of the chosen degrees, then include the reversed pair. This covers every possibility because every split has a factor of degree at most seven. The [checker](check_family.py) performs this calculation independently of the parent program.

- If $m\ne n$, the only ordered pairs are $(1,R_{m,n})$ and $(R_{m,n},1)$.
- If $m=n$, there are also $(1+t,T_{m,n})$ and its reverse, with $T_{m,n}=R_{m,n}/(1+t)$ of degree 13. These are the only other pairs. Every coefficient through degree 13 in $T_{m,n}$ is positive.

The [tree classification](../README.md) now applies. The first two splits yield full binary prefix and suffix codes. The extra splits yield full suffix trees over $X=\lbrace b,aa,ab\rbrace$ or $Y=\lbrace a,ba,bb\rbrace$, or their binary reversals. Their internal counts by binary length are $T_{m,n}$. These families are nonempty because the layer counts of leaves and internal nodes are nonnegative and sum to the available nodes at every step.

### A second way to certify the list

The polynomial $q$ is irreducible modulo 3. For $m\ne n$ let $g=s_{m,n}$. For $m=n$ put

$$
g=s_{m,m}/(1+t)=1-t+3t^2-t^3+t^4+(2+m)t^5.
$$

Then $g$ is irreducible modulo the prime at row $m$ and column $n$.

| $m$ | $n=0$ | $n=1$ | $n=2$ |
|---:|---:|---:|---:|
| 0 | 3 | 2 | 5 |
| 1 | 5 | 7 | 3 |
| 2 | 5 | 2 | 5 |

The [independent certificate](irreducible.py) tests every monic divisor through half the degree. Each reduction preserves degree, and the integer polynomials are primitive since their constant terms are one. Thus $q,g$ are irreducible over the rationals.

Unique factorization now suffices. Both desired factors have constant term one, fixing their normalization. Isolating $q$ gives a negative coefficient at degree four. If $m\ne n$ this excludes the only nontrivial partition of the irreducibles. If $m=n$, isolating $g$ also fails since its linear coefficient is negative. Only $1+t$ can stand alone, and $qg$ has strictly positive coefficients through degree 13.

## Why the minimum drops

**One word is always possible.** In each of the nine profiles, the coefficients of $R_{m,n}$ at degrees 1 through 14 are at least two. Given any one word from the table, reserve all its proper prefixes as internal nodes of a full binary prefix tree. Its own layer has a leaf available, and there is room for every ancestor. Filling the remaining internal quotas arbitrarily yields a positive completion. The checker constructs and verifies one for every singleton in every table.

**Unequal counts, ten tables.** When $m\ne n$, only binary prefix or suffix trees remain. The words $aa$ and $aababaa$ belong to every table and are comparable by both prefix and suffix. They cannot both be leaves in either orientation.

**Equal nonzero counts, five tables.** Here the other tree classes still exist. Choose a six-letter $z\in L$ and take $v=aabaabbaa\cdot z$. The multiplier $aabaabbaa$ belongs to $xAbK$, so $v$ is a new 15-letter word. The words $aa$ and $v$ contradict every tree class.

- The binary conflict holds at both ends of $v$.
- In either direction $v$ ends in $baa$. Any successful parse over $X$ therefore ends with the block $aa$. In that tree $aa$ would be a proper block suffix of $v$.
- In either direction $v$ starts with $a$, so a parse over $Y$ begins with the single block $a$. The remaining length-14 suffix would have to be an internal node. The internal quota polynomial has degree 13.

The parent note gives the threshold three for $m=n=0$. This proves the entire table of minima. The column counting all obstructed pairs is an additional enumeration by the ancestor quotas in that note. Its values are $12+9n$ for unequal counts and $4n$ for equal counts. [cases.json](cases.json) lists each profile, the internal quotas and the actual obstructed pairs.

**Why the profile matters.** For either exhibited pair, reverse the longer word. It now ends in $abaa$ and has a successful $Y$-parse ending in the blocks $ba,a$. The shorter word parses as $a,a$. The two are incomparable by block suffix. Without fixed quotas, use all of their proper block suffixes as internal nodes, complete the tree, then reverse back. This supplies a positive completion.

## Reproduction and scope

From the repository root run `python variants/check_family.py` with Python 3.10 or newer. It needs no third-party packages. It checks all 65,536 masks, all singleton constructions, all length splits, all prescribed pairs and the consistency of the recorded results. Run `python variants/irreducible.py` for the second length-factor check.

The [AI Math report, r3](https://github.com/egilburg/aimath/tree/85f3b3bd32389a9bccf05c3656161a92350e839c/four_word_positive_code_completion) gives an unrestricted four-word obstruction. Its four words remain present in seven of the 15 additional tables. In the other eight, choosing $babab$ as an extra term removes that word from the completed table. Our question keeps the full histogram and uses a different obstruction.

[Siyuan Li organized the original project](https://hexagonmath.org/2612.04440v1), in which AI agents produced the signed construction and its proof. AI agents varied its right factor, derived the threshold calculation and wrote and checked this extension. The scope is the displayed family with fixed $Q,B$. No historical priority or human peer review is claimed. Any proof-assistant work elsewhere in the repository should be read according to its stated scope. This extension is supported by the argument above and executable finite checks.
