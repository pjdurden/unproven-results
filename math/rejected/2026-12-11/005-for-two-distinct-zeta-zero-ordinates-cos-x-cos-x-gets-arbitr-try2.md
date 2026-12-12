# For two distinct zeta-zero ordinates, cos(γx) + cos(δx) gets arbitrarily close to -2 but never reaches it

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [005-for-two-distinct-zeta-zero-ordinates-cos-x-cos-x-gets-arbitr-try2.lean](005-for-two-distinct-zeta-zero-ordinates-cos-x-cos-x-gets-arbitr-try2.lean)

## Result
Take two nontrivial zeros s and t of ζ in the critical strip with positive ordinates γ = Im s and δ = Im t, and suppose γ ≠ δ. The two-wave sum f(x) = cos(γx) + cos(δx) then has two properties:
1. f(x) ≠ -2 for every real x, so the value -2 is never reached;
2. for every ε > 0 there is an x with f(x) < -2 + ε, so -2 is the infimum of f.

This is the two-term version of the mechanism in Ingham's argument: the oscillating terms of the explicit formula line up against each other as closely as you like, but never exactly. Without arithmetic information, both parts can fail. If δ = 2γ, then f(x) = cos(γx) + cos(2γx) ≥ -9/8, so the infimum is not -2. If δ = 3γ, then x = π/γ gives f(x) = -2, so the value is reached.

## How it follows from the hypothesis
1. **No rational ratio** (`ratio_irr`). γ and δ are distinct elements of `zetaZeroOrdinates`. Suppose δ = qγ for some rational q. Then the finite sum over {γ, δ} with coefficients q and -1 vanishes, so linear independence (`linearIndependent_iff'`) forces -1 = 0, a contradiction.
2. **-2 is never reached** (`never_neg_two`). Both cosines are at least -1, so f(x) = -2 forces cos(γx) = cos(δx) = -1. By `Real.cos_eq_one_iff` applied to γx + π and δx + π, there are integers n and k with γx = (2n-1)π and δx = (2k-1)π. Eliminating x gives δ(2n-1) = γ(2k-1). Since 2n-1 is odd, it is nonzero, so δ = ((2k-1)/(2n-1))γ, which contradicts step 1.
3. **The periods generate a dense group.** The ratio of the periods P = 2π/γ and Q = 2π/δ is P/Q = δ/γ, which is irrational by step 1. By `dense_addSubgroupClosure_pair_iff`, the group {mP + nQ : m, n integers} is dense in ℝ.
4. **Approximate alignment** (`approach`). Choose mP + nQ = h within η = min(1, ε)/γ of π/γ - π/δ, and let e = h - (π/γ - π/δ). Put x = π/δ + nQ. Then δx = π + 2πn exactly, so cos(δx) = -1. Also γx = π + γe - 2πm, so cos(γx) = -cos(γe).
5. **Estimate.** Let w = γ|e|. Then w < 1 and w < ε. Using cos y ≥ 1 - y²/2, we get f(x) = -cos(γe) - 1 ≤ -2 + w²/2 ≤ -2 + w/2 < -2 + ε.

## Why the hypothesis is needed
Both parts depend on γ/δ being irrational, and nothing proved about specific zeros rules out rational ratios. As shown above, a ratio of 2 makes part 2 false, and a ratio of 3 makes part 1 false. Mathlib cannot exclude either case for actual zeta zeros. It also cannot show the statement is vacuous, because it does not know whether such zeros exist. Linear independence is exactly what removes these rational relations, and density plus the trigonometric estimate turn that into the oscillation statement.

```lean
/-- For two nontrivial zeta zeros with distinct positive ordinates `γ, δ`, the two-wave sum
`cos (γ x) + cos (δ x)` never equals `-2` but comes arbitrarily close to `-2`. -/
def Result : Prop :=
  ∀ s t : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → 0 < s.im →
    0 < t.re → t.re < 1 → riemannZeta t = 0 → 0 < t.im → s.im ≠ t.im →
    (∀ x : ℝ, Real.cos (s.im * x) + Real.cos (t.im * x) ≠ -2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x : ℝ, Real.cos (s.im * x) + Real.cos (t.im * x) < -2 + ε)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim says the same thing as `Result`. For any two zeros in the critical strip with positive, distinct ordinates γ ≠ δ, cos(γx) + cos(δx) is never −2 for any real x, and for every ε > 0 some x gives a value below −2 + ε. The English adds nothing beyond that. The δ = 2γ and δ = 3γ examples are commentary on why a rational ratio would break the claim, not part of it.
- **FROM_WILD ,  trivial, instantiated use:** The proof applies linear independence over ℚ to just one pair {γ, δ}, and only to get that γ/δ is irrational. That is the weakest possible special case of the conjecture. Everything after that is known mathematics: two numbers with an irrational ratio generate a dense subgroup of ℝ, which is Kronecker's theorem in one dimension, plus an elementary cosine bound.
  - The two parts of the conclusion are just a rephrasing of "γ/δ is irrational." For distinct positive γ and δ, the infimum of cos(γx) + cos(δx) equals −2 and is never attained exactly when γ/δ is irrational. So the result is close to equivalent to "no two ordinates have a rational ratio," which is a much weaker statement than the hypothesis.
  - None of the "wild" content of the conjecture is used: no relations among three or more zeros, no explicit formula, nothing about Ingham or Mertens. The link to Ingham's argument is only an analogy. Ingham uses Kronecker's theorem on many zeros at once to make M(x)/√x unbounded, and this result does nothing comparable.
  - Weak "no rational ratio" conditions like this one are already studied separately from the full conjecture: Grosswald's weakened hypotheses, Anderson–Stark, and the 1-independence numerics of Bateman et al. So the pairwise version is a known, separate assumption, not new mileage from the conjecture.
- **NOVELTY:** Search: "linear independence zeta zeros ordinates ratio irrational Kronecker cos(γx)+cos(δx) Ingham Mertens". I found no paper stating this exact two-cosine fact for zeta zeros. The fact itself is the textbook two-frequency case of Kronecker/Weyl: cos a + cos b = −2 needs both phases at π mod 2π, which an irrational ratio rules out exactly but allows approximately. The way Kronecker turns linear independence into phase alignment is the core of Ingham's 1942 argument, as described in arXiv:1209.3843 §2. Calling this "known" is a judgement that a textbook special case is known, not a citation of a paper that states it.
- **Verdict: not worth keeping.** The Lean proof is correct, but the result says nothing more than "the ratio of two ordinates is irrational." Sources:
  - [Linear relations of zeroes of the zeta-function (arXiv:1209.3843)](https://arxiv.org/pdf/1209.3843)
  - [ar5iv version](https://ar5iv.labs.arxiv.org/html/1209.3843)
  - [An effective Linear Independence conjecture for the zeros of the Riemann zeta function (arXiv:2311.04860)](https://arxiv.org/pdf/2311.04860)
  - [Martin, Toronto slides](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
