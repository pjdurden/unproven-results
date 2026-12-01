# Möbius disjointness implies that no zero-entropy sequence predicts μ better in mean square than the constant 0, and the two statements are equivalent

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [098-m-bius-disjointness-implies-that-no-zero-entropy-sequence-pr-try2.lean](098-m-bius-disjointness-implies-that-no-zero-entropy-sequence-pr-try2.lean)

## Result
Take any compact metric system (X, T) with T continuous and topological entropy zero, any continuous f : X → ℝ, and any starting point x. Then f(Tⁿx) predicts the Möbius function no better in mean square than the trivial guess 0, up to an error that vanishes as N grows. For every ε > 0 and all large N,

(1/N) Σ_{n<N} (μ(n) − f(Tⁿx))² ≥ (1/N) Σ_{n<N} μ(n)² − ε.

The right-hand side is the mean-square error of the guess 0. So every deterministic predictor has an asymptotic mean-square error of at least the density of squarefree integers.

The converse also holds and is proved below: Result implies Hypothesis. So this "unpredictability" form is equivalent to Sarnak's conjecture.

## How it follows from the hypothesis
1. Expand the square: Σ(μ − b)² = Σμ² − 2Σμb + Σb², with b(n) = f(Tⁿx). This is lemma `sq_expand1`.
2. The hypothesis gives (1/N)Σμ(n)b(n) → 0. So for large N this average is below ε/2.
3. The term (1/N)Σb² is nonnegative. An algebra step (`pred_alg`) then gives (1/N)Σ(μ−b)² ≥ (1/N)Σμ² − ε.
4. Converse (`reverse`):
   - f is bounded by some M on the compact space, so (1/N)Σb² ≤ M².
   - Apply Result to the scaled observables ±t·f, which are still continuous on the same zero-entropy system, with t = a/(M²+1) and ε = t·a.
   - Expanding the square (`sq_expand'`) gives 2t·|(1/N)Σμb| < 2ta. The scaling is what makes this work.
   - So the correlation eventually lies in (−a, a) for every a > 0. That is the hypothesis.

## Why the hypothesis is needed
Result implies Hypothesis (theorem `reverse`). So a proof of Result without the hypothesis would prove Sarnak's conjecture, which is open. The content is entirely the wild claim, stated as a prediction statement: the asymptotically best deterministic low-complexity predictor of μ in mean square is the constant 0.

```lean
open Filter Topology Finset

/-- No continuous observable of a zero-entropy compact metric system predicts the Möbius
function asymptotically better, in mean square, than the constant predictor `0`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        (1 / (N : ℝ)) * ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 - ε ≤
        (1 / (N : ℝ)) * ∑ n ∈ range N,
          (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I'd drop it. Result is Sarnak's conjecture with the square expanded, so it adds nothing.

- **MATCH.** The English describes the Lean Result correctly: for all large N, (1/N)Σ(μ−b)² ≥ (1/N)Σμ² − ε, for every continuous f on a compact zero-entropy system and every starting point x. Calling the right-hand side "density of squarefree integers" relies on the known fact that the squarefree density is 6/π². That is fine. The headline also says the two statements are equivalent, which is more than Result itself says. That rests on a separate theorem `reverse`, which you didn't say Lean checked. I checked its sketch by hand and it is correct: scale f by ±t with t small, and the t² term disappears. So the overclaim is true, and I didn't mark MATCH down for it.
- **FROM_WILD.** Expanding the square turns Result into: for all large N, −2·avg(μb) + avg(b²) ≥ −ε. Since avg(b²) ≥ 0, this follows straight from avg(μb) → 0. The submission itself proves `reverse`: applying Result to ±t·f recovers the hypothesis. So Result is logically equivalent to Sarnak's conjecture, only reworded as a prediction statement. Your rule says to answer NO for a restatement. The hypothesis does all the work, but the conclusion is the hypothesis in different words. The proof is one line of algebra plus a standard scaling step, with no new mathematical content.
- **NOVELTY.** No paper I found uses the "mean-square predictor" wording. Still, saying that orthogonality to a family closed under scaling is the same as "0 is the best L² predictor" is textbook Hilbert-space folklore, the projection argument. And the conjecture itself is well known in exactly the orthogonality form: see Ferenczi–Kułaga-Przymus–Lemańczyk's survey and the 2202.09491 paper. I marked it KNOWN in substance. Search: "Möbius disjointness equivalent formulation mean square prediction zero entropy".

Sources:
- [Sarnak's Conjecture – what's new (arXiv 1710.04039)](https://arxiv.org/pdf/1710.04039)
- [arXiv 2202.09491](https://pdf.arxiv.org/pdf/2202.09491)
- [arXiv 1704.03506](https://arxiv.org/pdf/1704.03506v1)
- [Springer chapter 10.1007/978-3-319-74908-2_11](https://dx.doi.org/10.1007/978-3-319-74908-2_11)
