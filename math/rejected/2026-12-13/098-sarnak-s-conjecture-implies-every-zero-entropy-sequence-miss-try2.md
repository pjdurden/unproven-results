# Sarnak's conjecture implies every zero-entropy sequence misses the Möbius function on average by at least 1/6

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [098-sarnak-s-conjecture-implies-every-zero-entropy-sequence-miss-try2.lean](098-sarnak-s-conjecture-implies-every-zero-entropy-sequence-miss-try2.lean)

## Result
Take any topological dynamical system (X, T) where X is a compact metric space, T is continuous and the topological entropy is zero. Take any continuous f : X → ℝ and any point x. Then for all sufficiently large N,

(1/N) ∑_{n<N} |μ(n) − f(Tⁿx)| ≥ 1/6.

So no deterministic (zero-entropy) process can track the Möbius function in mean, even approximately. Its average error stays bounded away from zero. A ±1/0-valued zero-entropy predictor is off by at least 1 wherever it is wrong and by at most 2 anywhere. So it gets μ(n) wrong on at least 1/12 of the integers below N, for every large N.

## How it follows from the hypothesis
1. **Basel-type bound.** ∑_{d=2}^{D} 1/d² ≤ 3/4. Split off the d = 2 term and telescope the rest using 1/d² ≤ 1/(d−1) − 1/d (Lemmas `sum_inv_sq_le` and `sum_inv_sq_le'`).
2. **Counting multiples.** Among 1, …, M there are at most M/q multiples of q (Lemma `card_mult_le`). The proof injects them into k ↦ kq on 1, …, ⌊M/q⌋.
3. **Non-squarefree numbers are sparse.** Each non-squarefree n ≤ M is divisible by d² for some 2 ≤ d ≤ M. A union bound with steps 1 and 2 gives at most (3/4)M of them (Lemma `card_not_sqfree_le`).
4. **Energy of μ.** μ(n)² = 1 when n is squarefree. Together with step 3 this gives ∑_{n≤M} μ(n)² ≥ M/4 (Lemma `sum_moebius_sq_ge`).
5. **Pointwise inequality.** Since |μ(n)| ≤ 1, we have μ(n)² − μ(n)a_n = μ(n)(μ(n) − a_n) ≤ |μ(n) − a_n|. Here a_n = f(Tⁿx).
6. **Using the hypothesis.** Summing step 5 gives (1/N)∑|μ − a| ≥ (1/N)∑μ² − (1/N)∑μ·a. Sarnak's conjecture for the given system says (1/N)∑μ(n)f(Tⁿx) → 0, so eventually this term is below 1/30. Step 4 gives (1/N)∑μ² ≥ (N−1)/(4N) ≥ 1/5 once N ≥ 5. Hence the average error is at least 1/5 − 1/30 = 1/6.

## Why the hypothesis is needed
The Result is a lower bound on the Besicovitch distance from μ to the orbit sequences of every zero-entropy system at once. This includes systems of arbitrary complexity below positive entropy, and arbitrary continuous observables and starting points. Unconditionally, Möbius orthogonality is known only for particular families: periodic, nilsystems, some horocycle and rank-one flows, automatic sequences. Being Besicovitch-far from all zero-entropy sequences is not known without some form of disjointness. The squarefree density only supplies the "energy" of μ. The step that stops an arbitrary zero-entropy sequence from absorbing that energy is exactly the vanishing of the correlation (1/N)∑μ(n)f(Tⁿx), and that is the content of the conjecture.

```lean
open Filter Topology Finset

/-- Every zero-entropy orbit sequence stays at mean distance at least `1/6` from the
Möbius function, for all large `N`. -/
def Result : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (f : X → ℝ), Continuous f → ∀ x : X,
      ∀ᶠ N : ℕ in atTop,
        (1 / 6 : ℝ) ≤ (1 / (N : ℝ)) *
          ∑ n ∈ range N, |((ArithmeticFunction.moebius n : ℤ) : ℝ) - f (T^[n] x)|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement says the same thing as the Lean `Result`. Both say: for every compact metric X, every continuous T with zero `coverEntropy`, every continuous real f and every point x, the average (1/N)∑_{n<N} |μ(n) − f(Tⁿx)| is at least 1/6 for all large N. The "at least 1/12 wrong" remark for ±1/0-valued predictors adds nothing new. It follows directly from the same bound, since such a predictor differs from μ(n) by at most 2.
- **From the wild part.** The Result is a weaker, quantitative restatement of the hypothesis, and the hypothesis is used directly. The argument has three parts:
  - Apply Sarnak's conjecture to the given (X, T, f, x) to make the correlation (1/N)∑μ(n)f(Tⁿx) small.
  - Use the pointwise inequality μ² − μa ≤ |μ − a|, which holds because |μ| ≤ 1.
  - Bound the "energy" (1/N)∑μ(n)² from below by 1/5. This uses squarefree density, via a crude Basel-type estimate (∑_{d≥2} 1/d² ≤ 3/4), which is elementary and unconditional.
  
  In short, "μ is orthogonal to a, and μ has positive mean square, so a stays a fixed average distance from μ." That one-line Hilbert-space remark applies to any sequence with positive mean square that is orthogonal to a family. It adds no new idea and nothing specific to number theory or dynamics. All the depth comes from the hypothesis, and the deduction itself is trivial. That is exactly the "trivial use / corollary of the hypothesis" case, so the answer is NO. The writeup also claims it is "not known without some form of disjointness." That may be true, but it only shows the Result is weaker than Sarnak's conjecture, not that it is worth keeping. The constant 1/6 is an artifact of the crude estimates. The natural constant would come from 6/π² and how fast the correlation decays.
- **Novelty.** I didn't find this exact quantitative statement in print. The idea that Sarnak's conjecture keeps μ away, in the Besicovitch distance, from zero-entropy and deterministic sequences is standard background in the Sarnak-conjecture literature, for example the survey cited as the source and the work on Besicovitch/Toeplitz approximation. I ran one search ("Möbius function Besicovitch distance zero entropy sequences Sarnak conjecture approximated"). The closest hits were the polynomial-Sarnak counterexample built on Besicovitch approximation, slow-decay examples, and orthogonality to deterministic sequences. None of them states this inequality, which is expected, since nobody would write up such a trivial corollary as a result.
- **Verdict.** Not worth keeping. It is a weakened, quantitative corollary of the conjecture, obtained by an elementary orthogonality argument.

Sources:
- [arXiv 1710.04039 (survey cited as source)](https://arxiv.org/pdf/1710.04039)
- [arXiv 2002.12421 ,  counter-example for polynomial Sarnak (uses Besicovitch approximation)](https://arxiv.org/pdf/2002.12421)
- [arXiv 2202.09491 ,  slow-decay Möbius averages in zero-entropy systems](https://pdf.arxiv.org/pdf/2202.09491)
- [arXiv 2105.11737 ,  arithmetic functions orthogonal to deterministic sequences](https://arxiv.org/pdf/2105.11737)
- [arXiv 1410.1673 ,  Chowla and Sarnak conjectures from ergodic theory point of view](https://arxiv.org/pdf/1410.1673)
