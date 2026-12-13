# Sarnak's conjecture implies that the Möbius function averages to zero against every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [098-sarnak-s-conjecture-implies-that-the-m-bius-function-average-try1.lean](098-sarnak-s-conjecture-implies-that-the-m-bius-function-average-try1.lean)

## Result

Fix a period q ≥ 1 and a real sequence g with g(n+q) = g(n) for all n. Then

  (1/N) · Σ_{n<N} μ(n) g(n) → 0 as N → ∞.

Some special cases:
- g ≡ 1 gives M(N) = o(N), which is equivalent to the Prime Number Theorem.
- If g is the indicator of a residue class, the Result says that μ sums to o(N) along each arithmetic progression a mod q.
- g = cos(2π a n / q) gives twists of μ by roots of unity.

## How it follows from the hypothesis

1. Let X_q = {i ∈ ℕ : i < q}, with the metric it inherits from ℕ. It is finite, so it is compact and its topology is discrete. Set T(i) = (i+1) mod q. T is continuous because the topology is discrete.
2. **Lemma: finite systems have zero entropy.** Let X be a finite nonempty metric space and T a continuous map on X.
   - Write coverEntropy as a supremum over the entourages U_ε = {dist < ε}.
   - Fix ε > 0. The entourage V = U_{ε/2} is symmetric and contains the diagonal, so every point lies in its own dynamical V-ball. So the finite set X is a (V, n)-dynamical cover of X for every n.
   - Mathlib's single-cover bound gives coverEntropyEntourage(V∘V) ≤ log|X| / n.
   - By the triangle inequality, V∘V ⊆ U_ε. Since coverEntropyEntourage is antitone in the entourage, the same bound holds for U_ε, for every n ≥ 1.
   - A short real/EReal argument shows that a quantity bounded by log|X|/n for every n ≥ 1 is ≤ 0.
   - `coverEntropy_nonneg` gives ≥ 0, so the entropy is 0.
3. Apply the hypothesis to (X_q, T) with the observable f(i) = g(i) and starting point 0.
4. By induction, Tⁿ(0) = n mod q. Periodicity gives g(n mod q) = g(n). So the averages in the hypothesis equal the averages in the Result for every N, and the limit carries over.

## Why the hypothesis is needed

The case g ≡ 1 alone says M(N) = o(N), which is equivalent to the Prime Number Theorem. The residue-class case is the Möbius form of the Prime Number Theorem in arithmetic progressions. Mathlib proves neither of these. Apart from its definition, Mathlib says nothing about how μ is distributed, so the hypothesis is the only thing that controls these averages. The rest of the proof only builds a zero-entropy system and computes its orbit.

```lean
open Filter Topology Finset

def Result : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ g : ℕ → ℝ, (∀ n, g (n + q) = g n) →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * g n)
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what the Lean `Result` says and no more. Lean's `moebius 0 = 0`, so starting the sum at n=0 changes nothing. The PNT and residue-class special cases are stated correctly.
- **FROM_WILD: NO.** The hypothesis is only used at its simplest instance. A periodic sequence is an observable on a finite rotation (ℤ/q, i ↦ i+1), and that system has zero entropy for trivial reasons. Sarnak himself lists this as the "periodic" example. The only real work in the Lean proof is the routine lemma that a finite system has zero entropy. Nothing from the deep part of the conjecture is used. The result also holds unconditionally: Möbius sums over arithmetic progressions are o(N) by Dirichlet / PNT in arithmetic progressions (e.g. Siegel–Walfisz). So the hypothesis stands in for known mathematics that Mathlib lacks; it isn't doing anything wild. The write-up's line "Why the hypothesis is needed" is about Mathlib's gaps, not about the mathematics.
- **NOVELTY: KNOWN.** The literature says outright that Möbius disjointness from periodic sequences is equivalent to PNT in arithmetic progressions, and calls this the trivial or base case of Sarnak's conjecture. Ferenczi–Kułaga-Przymus–Lemańczyk note that the one-point system already gives PNT, and Fei Wei states the periodic equivalence.
- **Verdict:** Don't keep it. It is a special case of the conjecture, and that special case is a classical theorem.
- **Search:** "Sarnak conjecture periodic sequences equivalent prime number theorem arithmetic progressions Möbius disjointness".

Sources:
- [Tao, "Sarnak's Conjecture" (ar5iv 1710.04039)](https://ar5iv.labs.arxiv.org/html/1710.04039)
- [Fei Wei, arXiv 1810.07360](https://www.arxiv.org/pdf/1810.07360)
- [Ferenczi–Kułaga-Przymus–Lemańczyk, Sarnak's conjecture survey](https://dx.doi.org/10.1007/978-3-319-74908-2_11)
- [arXiv 1704.03506](https://arxiv.org/abs/1704.03506v2)
