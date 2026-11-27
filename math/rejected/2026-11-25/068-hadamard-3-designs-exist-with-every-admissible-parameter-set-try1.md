# Hadamard 3-designs exist with every admissible parameter set

- Hypothesis: #68 Hadamard conjecture ([file](../../hypotheses/068-hadamard-conjecture.md), [Lean](../../formal/H068.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [068-hadamard-3-designs-exist-with-every-admissible-parameter-set-try1.lean](068-hadamard-3-designs-exist-with-every-admissible-parameter-set-try1.lean)

## Result
For every k > 0 there is a family of exactly 2(4k-1) subsets of a 4k-point set such that:
- every member has exactly 2k points,
- the complement of every member is again a member,
- any three distinct points lie together in exactly k-1 members.

In other words, a self-complementary 3-(4k, 2k, k-1) design exists for every k. I could not compile the Lean here, so it is unchecked.

## How it follows from the hypothesis
1. Take H of order 4k and multiply each row by its entry in column o. The rows stay orthogonal and column o becomes all ones (`exists_norm`).
2. H times its transpose is a nonzero scalar over the rationals. A right inverse of a square matrix is also a left inverse, so the columns are orthogonal too (`col_orth`).
3. For a column j and a sign s, let the block (j,s) be the set of rows whose entry in column j is s. Two different pairs with the same block would give two columns with constant nonzero entrywise product, contradicting step 2, or opposite signs in one column (`blk_inj`). Using the columns other than o gives 2(4k-1) distinct blocks.
4. Orthogonality of column j with column o says column j sums to zero, so each block has 2k points (`blk_card`). Switching the sign complements a block (`blk_compl`).
5. For signs x, y, z, the indicator that they all agree is (1+xy+yz+xz)/4. Summing over all columns for three distinct rows, row orthogonality gives 4k/4 = k. Column o contributes 1, which leaves k-1 (`triple_count`).

## Why the hypothesis is needed
The result covers every k. Constructions such as those of Sylvester and Paley reach only some orders. Classically, the blocks of such a design through a fixed point, read as sign columns together with an all-ones column, form a Hadamard matrix of order 4k. An unconditional proof would therefore settle the Hadamard conjecture. This converse is not formalized here. The hypothesis only controls pairs of rows, while the result controls triples of points, block sizes and distinctness of blocks.

```lean
/-- For every positive `k` there is a family of `2 * (4 * k - 1)` subsets of a
`4 * k` point set, closed under complement, all of size `2 * k`, such that any three
distinct points lie together in exactly `k - 1` members. -/
def Result : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ F : Finset (Finset (Fin (4 * k))),
      F.card = 2 * (4 * k - 1) ∧
      (∀ B ∈ F, B.card = 2 * k ∧ Bᶜ ∈ F) ∧
      ∀ a b c : Fin (4 * k), a ≠ b → b ≠ c → a ≠ c →
        (F.filter (fun B => a ∈ B ∧ b ∈ B ∧ c ∈ B)).card = k - 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The three bullets agree with Result clause by clause: 2(4k-1) distinct blocks (a Finset), block size 2k, closure under complement, and exactly k-1 blocks through any three distinct points, for every k > 0.
- The phrase "every admissible parameter set" is acceptable only as meaning the Hadamard family 3-(4k,2k,k-1), not 3-designs in general.
- The case k=1 is degenerate (λ=0, all six 2-subsets of 4 points), and the English does not flag it.
- The converse and "would settle Hadamard" remarks are not in Result, but the text labels the converse as unformalized.

**FROM_WILD.** The result does not follow from known mathematics, and the hypothesis is used at every k. It fails because it is a restatement.
- A Hadamard 3-design 3-(4k,2k,k-1) exists if and only if a Hadamard matrix of order 4k exists, for each individual k.
- The passage is the standard dictionary: normalise one column, then read the remaining ± columns as complementary pairs of blocks. The inverse reads the blocks through a fixed point as sign columns and adds an all-ones column.
- The submission concedes this itself ("would therefore settle the Hadamard conjecture").
- Saying the hypothesis "only controls pairs of rows, while the result controls triples" does not add content. The triple count is the identity (1+xy+yz+xz)/4 summed over columns, so it is already determined by the pairwise conditions.
- Result is therefore the Hadamard conjecture in design language, order by order, not a consequence going beyond it.

**NOVELTY.** This is textbook material. I ran two searches, "Hadamard 3-design 3-(4k,2k,k-1) exists if and only if Hadamard matrix of order 4k…" and "Hadamard conjecture equivalent existence of Hadamard 3-designs…". I read search summaries only, not the full documents.
- [Design theory encyclopaedia note, hosted at Cameron's QMUL page](https://webspace.maths.qmul.ac.uk/p.j.cameron/design/encyc/topics/had.pdf): per the summaries, it gives exactly this construction. It normalises a row and uses the ±1 column sets of the other 4a-1 rows as blocks, giving a 3-(4a,2a,a-1) design. It says the matrix is recoverable up to equivalence. This is the proof given here with rows and columns swapped.
- [MathWorld, Hadamard Design](https://mathworld.wolfram.com/HadamardDesign.html): returned by the second search. The search summary reported the explicit "if and only if" for 3-(4a,2a,a-1) designs, and the equivalence for Hadamard designs of order 4m-1, without attributing either to a specific page.
- [Nakasora, Math. J. Okayama Univ.](https://www.math.okayama-u.ac.jp/mjou/mjou48/_03_nakasora.pdf): per the summary, treats (repeated) Hadamard 3-(n, n/2, n/4-1) designs as examples of self-complementary designs.
- [Stinson](https://cs.uwaterloo.ca/~dstinson/papers/C1.pdf): per the summary, shows that self-complementary designs are 3-designs and links certain parameter sets to Hadamard matrices.

Verdict: not worth keeping as a new consequence. At most it is a formalisation of a classical equivalence, and only one direction of it.
