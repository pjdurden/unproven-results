# Möbius disjointness implies that the Möbius function is orthogonal to every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [098-m-bius-disjointness-implies-that-the-m-bius-function-is-orth-try1.lean](098-m-bius-disjointness-implies-that-the-m-bius-function-is-orth-try1.lean)

## Result
Let q ≥ 1 and let a : ℕ → ℝ satisfy a(n + q) = a(n) for all n. Then

(1/N) · Σ_{n<N} μ(n) a(n) → 0 as N → ∞.

Take a to be the indicator of a residue class. Then for every modulus q and every residue r, the Möbius function sums to o(N) along the progression n ≡ r (mod q). Classically, this cancellation is the strength of the prime number theorem in arithmetic progressions.

## How it follows from the hypothesis
1. Let q ≥ 1. Build the cyclic space `Cyc q`, which is a copy of {0, …, q−1}. Give it the metric pulled back from ℝ along i ↦ i. Distinct points are at distance at least 1, so any map out of `Cyc q` is continuous. The space is finite, so it is compact. The rotation T(i) = (i + 1) mod q is a self-map of it.
2. Any continuous self-map T of a finite nonempty metric space has `coverEntropy T univ = 0`:
   - For each entourage U and each time n, the dynamical entourage is again an entourage, by uniform continuity. So it contains the diagonal.
   - Hence the whole space is a (U, n)-dynamical cover, and `coverMincard ≤ card X` for every n.
   - So log(coverMincard)/n ≤ log(card X)/n, and the right side tends to 0 in EReal. That makes the entropy at most 0.
   - Entropy is always at least 0, so it equals 0.
3. Apply the hypothesis to (`Cyc q`, T) with observable f(i) = a(i) and starting point 0.
4. By induction, Tⁿ(0) = n mod q, using (n mod q + 1) mod q = (n + 1) mod q.
5. Periodicity gives a(r + q·j) = a(r) by induction on j. Together with n = n mod q + q·(n / q), this gives a(n mod q) = a(n).
6. So f(Tⁿ 0) = a(n) for every n. The averages from step 3 are exactly those in the Result, so they tend to 0.

## Why the hypothesis is needed
Take a ≡ 1. The Result then says Σ_{n<N} μ(n) = o(N), which is classically equivalent to the prime number theorem. For general periodic a, it is Möbius cancellation in every residue class, which is the strength of the prime number theorem in arithmetic progressions. Mathlib proves neither statement. Here it comes only from applying the disjointness hypothesis to a finite rotation, which has zero entropy.

```lean
open Filter Topology Finset

/-- The Möbius function is asymptotically orthogonal to every periodic real sequence. -/
def Result : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (a : ℕ → ℝ), (∀ n, a (n + q) = a n) →
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * a n) atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean Result says the Möbius average against any q-periodic real sequence tends to 0. The English says the same, and the residue-class corollary follows directly from it, so it claims nothing extra. In Mathlib, μ(0) = 0, so starting the range at 0 does no harm. The framing "classically equivalent to PNT" is commentary, not part of the claim.
- **Not from the wild part.** The Result is a known, unconditional theorem. Orthogonality of μ to periodic sequences is equivalent to the prime number theorem in arithmetic progressions, and Davenport's theorem covers even rotations. The proof uses the hypothesis on a single trivial instance: a finite cyclic rotation, the most basic system that Sarnak's conjecture is already known to cover. The step showing that a finite system has zero entropy is routine work to fit the hypothesis, not mathematics that depends on it. So this is a special case of the conjecture, and that special case is a classical theorem. The writeup's "Why the hypothesis is needed" section really argues only that Mathlib hasn't formalized PNT in APs. That is a gap in the library, not a dependence on the conjecture. Not worth keeping as a consequence of the conjecture.
- **Novelty.** Search: "Sarnak Möbius disjointness periodic sequences prime number theorem arithmetic progressions zero entropy rotation". Wei (arXiv 1810.07360) states that disjointness of μ from periodic functions is equivalent to PNT in APs. Sarnak's original lectures list periodic and rotation systems as the known cases, and El Abdalaoui et al. cite Davenport for orthogonality to rotations.
- Sources:
  - [Wei, arXiv 1810.07360](https://www.arxiv.org/pdf/1810.07360)
  - [El Abdalaoui et al., arXiv 2006.07646](https://arxiv.org/pdf/2006.07646v1)
  - [Algom–Wang, arXiv 2202.09491](https://pdf.arxiv.org/pdf/2202.09491)
  - [Survey (Springer)](https://dx.doi.org/10.1007/978-3-319-74908-2_11)
  - [Ferenczi–Kułaga-Przymus–Lemańczyk survey, arXiv 1710.04039](https://arxiv.org/pdf/1710.04039)
