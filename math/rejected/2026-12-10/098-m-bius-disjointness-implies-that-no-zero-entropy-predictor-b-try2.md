# Möbius disjointness implies that no zero-entropy predictor beats the zero predictor in mean square

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [098-m-bius-disjointness-implies-that-no-zero-entropy-predictor-b-try2.lean](098-m-bius-disjointness-implies-that-no-zero-entropy-predictor-b-try2.lean)

## Result
Take a compact metric space X, a continuous map T : X → X with zero topological entropy, a continuous observable f : X → ℝ and a starting point x. Use the deterministic sequence a(n) = f(Tⁿx) as a predictor for the Möbius function. Then its mean-square error is asymptotically at least the energy of μ plus the energy of a. In symbols: for every ε > 0, for all large N,

(1/N) ∑_{n<N} (μ(n) − a(n))² ≥ (1/N) ∑_{n<N} μ(n)² + (1/N) ∑_{n<N} a(n)² − ε.

This is an asymptotic Pythagorean lower bound: μ is asymptotically perpendicular to every sequence a zero-entropy process generates. Among all such predictors, always predicting μ(n) = 0 is asymptotically optimal. No zero-entropy dynamics, however it is tuned, brings the mean-square error below the trivial level 6/π², which is the density of squarefree numbers. The predictor's own energy can only make the error larger.

## How it follows from the hypothesis
1. Fix the system, f and x. Write m(n) = μ(n) and a(n) = f(Tⁿx). Expand (m − a)² = m² + a² − 2ma pointwise and sum. This gives, for each N, the exact identity in lemma `avg_sq_expand`: avg (m − a)² = avg m² + avg a² − 2 · avg (m·a).
2. Apply the hypothesis to (X, T, f, x). It says that avg (m·a) = (1/N) ∑ μ(n) f(Tⁿx) tends to 0.
3. Given ε > 0, the set {y : y < ε/2} is a neighbourhood of 0 (`gt_mem_nhds`). So eventually avg (m·a) < ε/2.
4. Combine steps 1 and 3 with linear arithmetic. This gives avg (m − a)² ≥ avg m² + avg a² − ε for all large N.

## Why the hypothesis is needed
By the identity in step 1, the Result says exactly this: for every zero-entropy sequence a, the cross term avg μ·a is eventually at most ε/2. Applying the Result to −f and to multiples of f bounds the cross term from both sides, and that gives back the full disjointness statement. So the Result is as strong as the hypothesis.

Suppose some zero-entropy observable correlated with μ along a subsequence. Then a small multiple of it would be a deterministic predictor that beats the zero predictor, which contradicts the Result.

Unconditionally, Möbius disjointness is known only for special classes of systems, such as rotations, nilsystems and some horocycle flows. For a general continuous zero-entropy system, nothing known rules out such a predictor. The wild claim is what supplies this.

```lean
open Filter Topology Finset

/-- No deterministic (zero-entropy) predictor of the Möbius function has asymptotic
mean-square error below the Pythagorean bound `avg μ² + avg a²`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        (1 / (N : ℝ)) * ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2
          + (1 / (N : ℝ)) * ∑ n ∈ range N, (f (T^[n] x)) ^ 2 - ε
          ≤ (1 / (N : ℝ)) *
              ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean Result only says that eventually avg(μ−a)² ≥ avg μ² + avg a² − ε. The English adds two things the Result doesn't contain. First, it says "no zero-entropy dynamics brings the error below 6/π²." That needs avg μ² → 6/π² (the density of squarefree numbers). It's a true, known fact, but it isn't in the formal statement. Second, it says "always predicting 0 is asymptotically optimal among all such predictors." That only follows informally, by dropping avg a² ≥ 0. These are small additions, but the English claims more than the Result states. Under a strict "no more" standard, that's NO.
- **FROM_WILD.** The Result is a restatement of the hypothesis. Expanding (μ−a)² = μ² + a² − 2μa exactly, the Result for f says avg(μ·f(Tⁿx)) ≤ ε/2 eventually. Applying it to −f (which is also continuous on the same zero-entropy system) gives the bound from below. So Result ⇔ Hypothesis, and the submission admits this itself ("the Result is as strong as the hypothesis"). The hypothesis is used in an essential way, but only because the Result is the hypothesis with a one-line algebraic identity attached. Nothing new comes from the wild assumption. This is the "restatement" case, so NO.
- **NOVELTY.** In the literature, disjointness is already read as "μ is orthogonal to (does not correlate with) every bounded deterministic sequence" (see Lemańczyk's survey and Tao's "Sarnak's conjecture – what's new"). The Pythagorean / mean-square version is just the polarization of that inner-product statement. I found no paper that states the mean-square form on its own, but that's only because it's too trivial to state, not because it's new. Search: "Sarnak Möbius disjointness equivalent formulation mean square prediction deterministic sequence orthogonality".
- **Verdict:** not worth keeping. It's a renamed copy of the conjecture.

Sources:
- [Sarnak's Conjecture – what's new (arXiv 1710.04039)](https://ar5iv.labs.arxiv.org/html/1710.04039)
- [Lemańczyk et al. survey (EMS)](https://ems.press/content/book-chapter-files/33259)
- [arXiv 2006.07646](https://arxiv.org/pdf/2006.07646v1)
- [Measure complexity and Möbius disjointness (arXiv 1707.06345)](https://arxiv.org/pdf/1707.06345)
