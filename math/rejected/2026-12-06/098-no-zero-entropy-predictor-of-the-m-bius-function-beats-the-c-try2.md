# No zero-entropy predictor of the Möbius function beats the constant 0

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [098-no-zero-entropy-predictor-of-the-m-bius-function-beats-the-c-try2.lean](098-no-zero-entropy-predictor-of-the-m-bius-function-beats-the-c-try2.lean)

## Result
Take a compact metric space X, a continuous map T : X → X with zero topological entropy, a continuous observable f : X → ℝ and a point x. Use the real numbers f(Tⁿx) as forecasts of μ(n). The forecast error is the mean absolute error

  E_N(f) = (1/N) ∑_{n<N} |μ(n) − f(Tⁿx)|.

The trivial forecast 0 has error E_N(0) = #{n < N : n squarefree}/N exactly. The Result says that no zero-entropy forecast does asymptotically better than this. For every ε > 0 and every large enough N,

  #{n < N : n squarefree}/N ≤ E_N(f) + ε.

So among all deterministic low-complexity predictors, the zero predictor is asymptotically optimal for the Möbius function in mean absolute error. This holds even though the predictor may take any real values and may come from an arbitrarily complicated zero-entropy system.

## How it follows from the hypothesis
1. A pointwise inequality for real numbers: if |m| = 1, then 1 = m·m = m(m − a) + m·a ≤ |m − a| + m·a for every real a.
2. If n is squarefree, then μ(n) = (−1)^{Ω(n)}, so |μ(n)| = 1. Step 1 gives 1 ≤ |μ(n) − f(Tⁿx)| + μ(n) f(Tⁿx). If n is not squarefree, then μ(n) = 0 and the right-hand side is |f(Tⁿx)| ≥ 0. So in both cases 1_{squarefree}(n) ≤ |μ(n) − f(Tⁿx)| + μ(n) f(Tⁿx).
3. Sum over n < N and divide by N:
  #{n<N squarefree}/N ≤ E_N(f) + (1/N)∑_{n<N} μ(n) f(Tⁿx).
4. The Sarnak hypothesis, applied to (X, T, f, x), makes the last average tend to 0. So it is eventually smaller than ε, which gives the Result.

## Why the hypothesis is needed
Steps 1 to 3 are elementary and hold for any sequence. All the force is in step 4. Without it, a forecast u(n) correlated with μ would lower the error below that of the zero forecast. The Result rules this out for every zero-entropy system: general zero-entropy subshifts, distal skew products on tori, and so on. For general zero-entropy systems no such statement is proved unconditionally. The known unconditional cases (rotations, nilsystems, automatic sequences, interval maps and others) are special classes. For a general continuous zero-entropy system nothing rules out a forecast that beats 0, and the Result needs the full uniformity over all such systems that the conjecture provides.

```lean
open Filter Topology

/-- No zero-entropy forecast of the Möbius function beats the zero forecast in mean absolute
error: the zero forecast has error exactly `#{n < N squarefree}/N`, and every forecast
`n ↦ f (T^[n] x)` coming from a zero-entropy topological dynamical system has error at least
that, up to any `ε > 0`, for all large `N`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X, ∀ ε > (0 : ℝ),
      ∀ᶠ N : ℕ in atTop,
        (((Finset.range N).filter Squarefree).card : ℝ) / (N : ℝ) ≤
          (1 / (N : ℝ)) *
            ∑ n ∈ Finset.range N, |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)| + ε
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English text says the same thing as `Result`, and no more. Squarefree count/N ≤ (1/N)∑|μ(n) − f(Tⁿx)| + ε eventually, for every zero-entropy (X, T), continuous f, point x and ε > 0. Calling 0 the "trivial forecast with error exactly #sf/N" is correct, because |μ(n)| = 1_{squarefree}(n). "Asymptotically optimal" is fair, since the statement holds up to any ε. I found no overclaim.

**From the wild part: NO.** The hypothesis is genuinely used, and the Result is not known unconditionally. But it is used in the most trivial way possible. The proof is one pointwise inequality, 1_sf(n) ≤ |μ(n) − a| + μ(n)·a, averaged over n < N. Sarnak's conclusion is then plugged in directly for the same (X, T, f, x). So the Result is a one-sided weakening of the hypothesis, just restated in forecasting language. The proof needs nothing beyond the hypothesis itself. It is also strictly weaker than Sarnak. Scaling f by a small c only gives c·avg(μf) ≤ c·avg_{n not squarefree}|f| + ε, so the Result does not even give back the conjecture. It does not combine Sarnak with any other input, and it does not reach anything that wasn't already obvious from the conjecture. The "mean absolute error" framing adds nothing. A hostile referee would call it a restatement or special case. Under your rubric ("used only in a trivial … way, or if it is a restatement or special case"), that means NO.

**Novelty.** I ran one search: "Möbius disjointness prediction forecast mean absolute error zero-entropy predictor squarefree density". It turned up no paper stating this exact MAE-versus-zero-forecast formulation. The closest hits:
- [Algom–Wang, arbitrarily slow decay in Möbius disjointness](https://arxiv.org/pdf/2202.09491) (also on [ar5iv](https://ar5iv.labs.arxiv.org/html/2202.09491)) and [its log-averaged version](https://arxiv.org/html/2406.06956v1): standard background on the conjecture.
- ["On (not) learning the Möbius function"](https://arxiv.org/pdf/2604.23427): close in spirit. It compares neural networks against the zero predictor in L², not zero-entropy systems in L¹.

The statement is folklore-level, so "not found" here does not mean it is a contribution.

**Verdict:** don't keep it. The Lean check is correct, but the content is just the hypothesis with an elementary inequality added.
