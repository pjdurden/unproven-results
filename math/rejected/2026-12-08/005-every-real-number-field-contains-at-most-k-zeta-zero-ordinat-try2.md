# Every real number field contains at most [K:ℚ] zeta zero ordinates

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [005-every-real-number-field-contains-at-most-k-zeta-zero-ordinat-try2.lean](005-every-real-number-field-contains-at-most-k-zeta-zero-ordinat-try2.lean)

## Result
Let K be a number field inside ℝ, that is, a subfield of ℝ that is finite-dimensional over ℚ. Then only finitely many positive ordinates of nontrivial zeta zeros lie in K, and there are at most [K:ℚ] of them.

Special cases:
- At most one ordinate is rational (K = ℚ).
- At most two ordinates lie in any real quadratic field ℚ(√d).
- For any real algebraic α of degree n, at most n ordinates can be written as P(α) with P ∈ ℚ[X].

## How it follows from the hypothesis
1. Fix a real number field K. Let T be the set of ordinates γ that lie in K.
2. The inclusion T → zetaZeroOrdinates is injective. Composing the independent family γ ↦ γ with this inclusion shows that the ordinates in T are ℚ-linearly independent as real numbers.
3. Each element of T lies in K, so the same family can be viewed as a family in K. The real family is this K-family followed by the ℚ-linear embedding K → ℝ. If a composite family is linearly independent, so is the inner family. So the family T → K is ℚ-linearly independent.
4. K is a finite-dimensional ℚ-vector space. A linearly independent family in a finite-dimensional space has a finite index type, so T is finite.
5. A linearly independent family has at most as many members as the dimension. So |T| ≤ finrank_ℚ K = [K:ℚ].

## Why the hypothesis is needed
Without the hypothesis, nothing is known about the arithmetic nature of zeta zero ordinates. Unconditionally, nobody can rule out that infinitely many ordinates are rational, or that infinitely many lie in ℚ(√2). No known result gives algebraic information about any single ordinate. The hypothesis is what turns the degree of K into a hard limit on how many zero heights K can contain.

The hypothesis also does more than rule out a few fixed linear relations. Step 3 moves the independence into the vector space K, and a dimension count then bounds a set of ordinates whose possible relations are not fixed in advance. The result is also strictly weaker than the hypothesis. A relation among transcendental ordinates is invisible to every number field, so the result does not just restate the hypothesis.

```lean
/-- Every real number field `K` contains only finitely many positive ordinates of
nontrivial zeta zeros, and at most `[K : ℚ]` of them. -/
def Result : Prop :=
  ∀ (K : IntermediateField ℚ ℝ), FiniteDimensional ℚ K →
    {γ : ℝ | γ ∈ zetaZeroOrdinates ∧ γ ∈ K}.Finite ∧
    Set.ncard {γ : ℝ | γ ∈ zetaZeroOrdinates ∧ γ ∈ K} ≤ Module.finrank ℚ K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. MATCH.** The English and the Lean say the same thing. For every finite-dimensional subfield K of ℝ, the set of ordinates in K is finite and has at most finrank_ℚ K elements. The listed special cases also follow directly: K = ℚ, K = ℚ(√d), and K = ℚ(α) (every P(α) lies in ℚ(α), which has degree n). Nothing extra is claimed.

**2. FROM_WILD: NO.** The hypothesis is really used, and the result is not known unconditionally. Nobody can currently prove that at most one ordinate is rational. But the Result is just a weaker special case of LI:
- Restrict the linearly independent family to the ordinates that happen to lie in K.
- That subfamily sits inside a finite-dimensional ℚ-space, so it is finite and has at most dim K members.

This is two standard library lemmas (an independent family in a finite-dimensional space is finite, and its size is at most the dimension) applied to a subfamily. There is no new arithmetic content.

The write-up's defence ("strictly weaker than the hypothesis", "relations not fixed in advance") actually confirms it is a weakening. It doesn't show it is a substantive consequence. Most specialists already expect LI to force every ordinate to be transcendental, so "at most [K:ℚ] algebraic ones in K" is a diluted version of the folklore view. This is the "special case of the hypothesis" situation, so the answer is NO.

**3. NOVELTY: NOT FOUND.** I ran one web search for "linear independence zeta zeros ordinates algebraic number field at most degree many zeros rational ordinate". It turned up nothing stating this exact bound. Results were LI surveys and related work: arXiv 1209.3843, 2311.04860, 1208.2684 and 1109.1788. The bound is presumably absent from the literature because it is too trivial to write down, not because it is new. Related observations do appear, such as LI implying the ordinates are not in arithmetic progression (1208.2684). Not worth keeping.

Sources:
- [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://ar5iv.labs.arxiv.org/html/1209.3843)
- [An effective Linear Independence conjecture… (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
- [The Riemann-zeta function on vertical arithmetic progressions (arXiv 1208.2684)](https://arxiv.org/pdf/1208.2684)
- [Nonzero values of Dirichlet L-functions in vertical arithmetic progressions (arXiv 1109.1788)](https://arxiv.org/pdf/1109.1788)
- [Shifting the ordinates of zeros of the Riemann zeta function (arXiv 2405.11084)](https://arxiv.org/pdf/2405.11084)
