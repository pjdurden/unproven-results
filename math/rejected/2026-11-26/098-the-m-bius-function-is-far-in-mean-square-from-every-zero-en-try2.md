# The Möbius function is far, in mean square, from every zero-entropy sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [098-the-m-bius-function-is-far-in-mean-square-from-every-zero-en-try2.lean](098-the-m-bius-function-is-far-in-mean-square-from-every-zero-en-try2.lean)

## Result
Take any compact metric space X with a continuous map T of zero topological entropy, any continuous f : X → ℝ and any point x. Then for all sufficiently large N,

(1/N) · Σ_{n<N} (μ(n) − f(Tⁿx))² ≥ 1/5.

So no deterministic zero-entropy process can follow the Möbius function, even on average. Every such sequence stays at mean-square (Besicovitch L²) distance at least 1/√5 from μ. In particular, μ is not of the form n ↦ f(Tⁿx) for any zero-entropy system.

## How it follows from the hypothesis
1. (`mu_sq_eq`) μ(n)² = 1 − [n is not squarefree].
2. (`nonsq_subset`) If n < N is not squarefree, then either n = 0 or d² ∣ n for some d with 2 ≤ d < N.
3. (`card_mult_le`) For m ≥ 1, at most N/m of the nonzero n < N are divisible by m.
4. (`sum_inv_sq_le`, `sum_inv_sq_le'`) Σ_{2≤d<M} 1/d² ≤ 3/4. This follows by a telescoping induction using 1/d² ≤ 1/(d−1) − 1/d.
5. (`card_nonsq_le`, `sum_mu_sq_ge`) Steps 2 to 4 show that at most 1 + 3N/4 of the n < N are not squarefree. So Σ_{n<N} μ(n)² ≥ N/4 − 1.
6. (`main`) Write a_n = f(Tⁿx). For each n, (μ(n) − a_n)² ≥ μ(n)² − 2μ(n)a_n. Summing gives Σ(μ − a)² ≥ N/4 − 1 − 2Σ μ(n)a_n.
7. (`main`) The hypothesis gives (1/N)Σ μ(n)a_n → 0, so this average is eventually below 1/80. For N ≥ 40 this gives Σ(μ − a)² ≥ N/4 − 1 − N/40 ≥ N/5.

## Why the hypothesis is needed
The lower bound only holds if μ is uncorrelated with the sequence that is supposed to approximate it. The hypothesis gives this for every zero-entropy sequence, however irregular, and that is the content of the conjecture. Steps 1 to 5 only show that μ² has positive density, and that cannot be enough on its own. μ² is Besicovitch almost periodic, so periodic sequences, which have zero entropy, come close to it in mean. The whole obstruction therefore lies in the signs of μ. To rule out a zero-entropy sequence that follows the signs of μ in mean square, one needs control over the correlations of μ with arbitrary deterministic sequences. That control is not available unconditionally in this generality.

```lean
open Filter Topology Finset

/-- The Möbius function stays at mean-square distance at least `1/√5` from every
sequence `n ↦ f(Tⁿ x)` produced by a zero-entropy topological dynamical system. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      ∀ᶠ N : ℕ in atTop, (1 / 5 : ℝ) ≤ (1 / (N : ℝ)) *
        ∑ n ∈ range N, (((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)) ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**1. Match.** The English matches Result. "For all sufficiently large N, (1/N)Σ(μ(n) − f(Tⁿx))² ≥ 1/5" is exactly the `∀ᶠ N in atTop` statement. The "in particular, μ is not of the form f(Tⁿx)" line follows directly from it, so the English claims nothing extra. The section "Why the hypothesis is needed" oversells the result, but it is commentary, not part of the claim.

**2. FROM_WILD: NO.** The result is a weak, one-line consequence of the hypothesis, applied to the very sequence it is about. It is the Pythagoras identity in mean:
‖μ − a‖² = ‖μ‖² + ‖a‖² − 2⟨μ, a⟩ ≥ ‖μ‖² − 2⟨μ, a⟩.
The hypothesis is used only to say ⟨μ, a⟩ → 0 for the same a = f(Tⁿx). The rest is the elementary fact that squarefree numbers have positive density, here bounded crudely by ≥ 1/4 instead of the true 6/π².

So Result is a weaker form of the conjecture: orthogonality, plus ‖μ‖ > 0, gives a distance gap. No new idea goes into it. The constant 1/5 is also lossy; the same argument gives about 6/π² + mean(a²). The proof does need the conditional input, but only in this trivial, instantiated way. That is a NO under the rules you set.

Even if Result turned out to be provable without the conjecture, it would still be a NO. I did not try to settle whether it can be proved unconditionally. Matomäki–Radziwiłł–Tao and Frantzikinakis–Host prove special cases, and I don't think they cover all zero-entropy systems with Cesàro averages.

**3. Novelty.** I found no source that states this exact mean-square bound with the constant 1/5. The idea behind it is folklore, though: Sarnak's conjecture implies μ cannot be approximated in the Besicovitch sense by deterministic sequences. There is also related work that applies Möbius disjointness to Besicovitch almost periodic sequences, and work on Toeplitz approximation in Besicovitch distance. Search: "Möbius function Besicovitch distance zero entropy sequences Sarnak conjecture approximation mean square".

**Verdict:** not worth keeping. It is a trivial corollary of the hypothesis and does not depend on anything wild beyond it.

Sources:
- [arXiv 2001.05947 – Weakly tame systems / Möbius disjointness for Besicovitch almost periodic sequences](https://arxiv.org/pdf/2001.05947)
- [arXiv 2002.12421 – Counterexample for polynomial Sarnak (Toeplitz approximation in Besicovitch distance)](https://arxiv.org/pdf/2002.12421v1)
- [arXiv 2009.04757 – Sarnak's Conjecture from the Ergodic Theory Point of View](https://arxiv.org/pdf/2009.04757)
- [arXiv 2202.09491 – Algom–Wang, slow rates in Möbius disjointness](https://pdf.arxiv.org/pdf/2202.09491)
- [Ferenczi–Kułaga-Przymus–Lemańczyk survey](https://www-users.mat.umk.pl/~mlem/files/FeKuLe.pdf)
