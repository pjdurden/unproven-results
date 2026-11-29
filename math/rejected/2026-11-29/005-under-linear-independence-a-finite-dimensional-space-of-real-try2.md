# Under linear independence, a finite-dimensional ℚ-space of reals contains at most as many zeta zero ordinates as its dimension

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [005-under-linear-independence-a-finite-dimensional-space-of-real-try2.lean](005-under-linear-independence-a-finite-dimensional-space-of-real-try2.lean)

## Result
Let V be any finite-dimensional ℚ-vector subspace of ℝ. Examples are ℚ, ℚ + ℚπ, a real number field K, or the ℚ-span of any r chosen real constants. Then V contains only finitely many positive ordinates of nontrivial zeta zeros, and at most dim_ℚ V of them.

Some consequences:
- At most one ordinate is rational.
- At most [K:ℚ] ordinates lie in a real number field K.
- At most r ordinates can be written as rational combinations of r fixed real numbers.

The converse also holds and is proved below. So this counting bound is equivalent to the hypothesis, not just a weaker form of it.

## How it follows from the hypothesis
1. Let s be the set of ordinates that lie in V. The hypothesis gives linear independence over the whole ordinate set. Composing with the injective inclusion of s into that set shows that the family on s is also linearly independent over ℚ in ℝ.
2. Every element of s lies in V, so the family factors through V as a map g : s → V. Composing g with the linear inclusion V → ℝ gives a linearly independent family, so g is linearly independent in V.
3. V is finite-dimensional. A linearly independent family in a finite-dimensional space has a finite index type, so s is finite.
4. A linearly independent family has at most finrank ℚ V members. Rewriting `ncard` as the cardinality of the finite type s gives the bound.

Converse (`reverse`):
1. Suppose some finite set F of ordinates satisfies a rational relation. Let V be the ℚ-span of F.
2. V has dimension at most |F|, and every element of F lies in V.
3. The counting bound gives |F| ≤ #(ordinates in V) ≤ dim V ≤ |F|. So dim V = |F|. This makes F linearly independent and forces every coefficient of the relation to be zero.

## Why the hypothesis is needed
Without the hypothesis, nothing stops many ordinates from sitting inside a small ℚ-space. For example, two rational ordinates would be allowed, or a whole arithmetic progression γ, 2γ, 3γ, ... on the line ℚγ. The theorem `reverse` shows the counting bound is equivalent to linear independence. So proving the bound without the hypothesis would settle the open conjecture itself.

The argument also uses linear algebra that the hypothesis does not state: independent families in finite-dimensional spaces are finite, the rank bound, and the dimension of a span. These steps turn a ban on individual relations into one count that covers every finite-dimensional subspace.

```lean
/-- Every finite-dimensional `ℚ`-subspace `V` of `ℝ` contains only finitely many zeta zero
ordinates, and at most `dim_ℚ V` of them. -/
def Result : Prop :=
  ∀ V : Submodule ℚ ℝ, FiniteDimensional ℚ V →
    (zetaZeroOrdinates ∩ (V : Set ℝ)).Finite ∧
    (zetaZeroOrdinates ∩ (V : Set ℝ)).ncard ≤ Module.finrank ℚ V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline English claim says the same thing as `Result`: every finite-dimensional ℚ-subspace V of ℝ holds finitely many ordinates, and at most dim_ℚ V of them. The listed consequences (at most one rational ordinate, at most [K:ℚ] in a real number field K, at most r in the span of r fixed reals) are special cases of V. The converse is extra commentary, not part of `Result`. It is described as proved separately, so it doesn't make the claim bigger than `Result`.
- **FROM_WILD: NO.** The write-up admits that `Result` is equivalent to `Hypothesis`. That makes it a restatement, not a consequence. Linear independence of a family just means every finite subfamily is independent. That is the same as saying no finite-dimensional subspace holds more members than its dimension. The proof only uses standard linear algebra: subfamilies of an independent family are independent, and an independent family in a space of dimension n has at most n members. It never touches anything about zeta zeros. Nothing like Ingham's Mertens consequence is reached. The wild hypothesis is just re-packaged.
- **NOVELTY: KNOWN.** The "finite-dimensional subspace" version is a textbook equivalent definition of linear independence, so it is folklore rather than a result. The specific consequences are the obvious corollaries people already use. For example, the shifted-ordinate paper notes that under LI no rational shift y ≠ 0 sends a zero to another zero. Numerical checks of small integer relations among the first ordinates (Bateman et al., cited in the effective-LI paper) also work at this level. I didn't find any paper stating the counting bound as a new theorem, and none would be expected, because it is a definition.
- **Verdict:** not worth keeping. It is a correct but tautological reformulation of the hypothesis.

Sources:
- [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://ar5iv.labs.arxiv.org/html/1209.3843)
- [Effective LI conjecture for zeta zeros (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
- [Shifting the ordinates of zeros of ζ (arXiv 2405.11084)](https://arxiv.org/pdf/2405.11084)
- [Ebadi, two-ordinate shifts (arXiv 2601.15610)](https://arxiv.org/pdf/2601.15610)
- [Greg Martin slides on LI](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
- [Nonzero values of Dirichlet L-functions in vertical APs (arXiv 1109.1788)](https://arxiv.org/pdf/1109.1788)
