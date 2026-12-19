# Sarnak's conjecture implies logarithmically averaged Möbius disjointness

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [098-sarnak-s-conjecture-implies-logarithmically-averaged-m-bius-try2.lean](098-sarnak-s-conjecture-implies-logarithmically-averaged-m-bius-try2.lean)

## Result
Take any compact metric system (X, T) where T is continuous and has zero topological entropy. Take any continuous f : X → ℝ and any point x. Then the logarithmic averages of μ(n) f(Tⁿx) tend to 0:

(1/H_N) · Σ_{n<N} μ(n) f(Tⁿx)/(n+1) → 0, where H_N = Σ_{n<N} 1/(n+1) ~ log N.

This is the logarithmic Sarnak conjecture (log-Sarnak), which is still open. Tao showed it is equivalent to the logarithmic Chowla conjecture. The Lean proof gets it from a general lemma: for any nonnegative, nonincreasing weights w with divergent sum, Cesàro orthogonality of a bounded sequence implies w-weighted orthogonality.

## How it follows from the hypothesis
1. **Bounded sequence.** Set a(n) = μ(n) f(Tⁿx). Since |μ| ≤ 1 and f is bounded on the compact space X, there is an M with |a(n)| ≤ M for all n.
2. **The hypothesis.** Applied to (X, T, f, x), it gives A(N)/N → 0, where A(N) = Σ_{n<N} a(n).
3. **Uniform bound on A(N).** Fix δ > 0. Pick n₀ with |A(n)/n| < δ for all n ≥ n₀. Then |A(n)| ≤ δn + n₀M for every n: below n₀ use the trivial bound, and at or above n₀ use step 2.
4. **Abel summation** (proved by induction): Σ_{n<N} w_n a_n = w_N A(N) + Σ_{n<N} (w_n − w_{n+1}) A(n+1).
5. **Weight identity** (also by induction): w_N(δN + C) + Σ_{n<N} (w_n − w_{n+1})(δ(n+1) + C) = δ W(N) + C w_0, where W(N) = Σ_{n<N} w_n.
6. **Combine.** All coefficients w_N and w_n − w_{n+1} are nonnegative because w is antitone. Putting step 3 into step 4 and using step 5 gives |Σ_{n<N} w_n a_n| ≤ δ W(N) + n₀M w_0.
7. **Divide by W(N).** Since W(N) → ∞, the term n₀M w_0 / W(N) tends to 0. With δ = ε/2, the weighted average is eventually below ε.
8. **Log weights.** Take w_n = 1/(n+1). These weights are antitone and nonnegative, and their partial sums diverge (Mathlib's divergence of the harmonic series).

## Why the hypothesis is needed
Without it, log-Sarnak is an open problem: no unconditional proof covers all zero-entropy systems. The Lean argument uses the hypothesis exactly once, as the Cesàro decay A(N) = o(N) in step 2. That decay is the open content of Sarnak's conjecture, applied to an arbitrary zero-entropy system rather than to a periodic one or any other already settled case. Everything else is unconditional summation by parts.

```lean
open Filter Topology Finset

/-- Logarithmically averaged Möbius disjointness: for every zero-entropy topological
dynamical system, every continuous observable and every starting point, the averages of
`μ(n) f(Tⁿ x)` with weights `1/(n+1)`, normalized by the harmonic sums, tend to zero. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      Tendsto
        (fun N : ℕ =>
          (∑ n ∈ range N, (1 / ((n : ℝ) + 1)) *
              (((ArithmeticFunction.moebius n : ℤ) : ℝ) * f (T^[n] x))) /
            ∑ n ∈ range N, (1 / ((n : ℝ) + 1)))
        atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`: the averages are weighted by 1/(n+1) and divided by the harmonic sums H_N, over the same class of systems (compact metric space, continuous T, zero cover entropy, continuous real-valued f, any starting point). Two small points don't change this. Mathlib sets μ(0)=0, so the n=0 term is harmless. Tao did prove that log-Sarnak is equivalent to log-Chowla ([arXiv 1605.04628](https://arxiv.org/pdf/1605.04628)), so that remark is also correct.
- **Why FROM_WILD is NO.** `Result` is only the hypothesis with a weaker kind of averaging. Plain (Cesàro) averages tending to 0 force log-weighted averages to tend to 0, for any bounded sequence. That step is a textbook Abel/partial-summation fact and has nothing to do with Möbius or dynamics. The proof is therefore the observation "the weaker averaging is implied by the stronger one", applied to the whole hypothesis. It is true that log-Sarnak is open and that `Result` does use the hypothesis's full content. Still, the only thing the proof adds is the standard weakening, so `Result` is a special case of the hypothesis with no new mathematics. As a hostile referee I mark it NO.
- **Novelty.** This implication is folklore and is stated explicitly in the literature:
  - The 2019 paper on Möbius orthogonality for zero-entropy systems ([ar5iv 1905.06563](https://ar5iv.arxiv.org/html/1905.06563)) says that "by the standard trick of summation by parts," Möbius orthogonality implies logarithmic Möbius orthogonality.
  - Algom–Wang ([arXiv 2406.06956](https://arxiv.org/pdf/2406.06956)) write out the summation-by-parts inequality that links Cesàro decay to logarithmic decay.
  - Background: Frantzikinakis–Host ([arXiv 1708.00677](https://arxiv.org/pdf/1708.00677)) and the survey "Sarnak's Conjecture – what's new" ([arXiv 1710.04039](https://arxiv.org/pdf/1710.04039)).
- **Verdict:** not worth keeping. It is a known, trivial corollary of the hypothesis.

Search run: "Sarnak conjecture implies logarithmically averaged Sarnak conjecture partial summation Tao".
