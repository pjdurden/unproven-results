# Möbius disjointness implies the Möbius function is orthogonal to every periodic sequence

- Hypothesis: #98 Sarnak Mobius disjointness conjecture ([file](../../hypotheses/098-sarnak-mobius-disjointness-conjecture.md), [Lean](../../formal/H098.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [098-m-bius-disjointness-implies-the-m-bius-function-is-orthogona-try1.lean](098-m-bius-disjointness-implies-the-m-bius-function-is-orthogona-try1.lean)

## Result
Let q ≥ 1 and let c : ℕ → ℝ be any sequence with period q. Then

(1/N) ∑_{n<N} μ(n) c(n) → 0.

Some special cases:
- **Constant weight.** Taking c ≡ 1 gives ∑_{n<N} μ(n) = o(N), which is equivalent to the Prime Number Theorem.
- **Arithmetic progressions.** Take c to be the indicator of n ≡ a (mod q). Then in every arithmetic progression, squarefree numbers with an even number of prime factors are asymptotically as common as those with an odd number.
- **Other weights.** The real and imaginary parts of Dirichlet characters are periodic, and so are Ramanujan sums, so the result covers them too.

## How it follows from the hypothesis
1. **A one-point set has entropy 0.** Fix a uniform space X, a map T, a point x and an entourage U. Every entourage contains the diagonal, so every dynamical entourage of U contains (z, z) for every z. So the finite set {x} is a dynamical cover of {x} at every time n. The minimal cover size is at most 1. It is not 0 because {x} is nonempty, so it equals 1. Since log 1 / n = 0 for every n, the limsup is 0. Taking the supremum over U gives coverEntropy T {x} ≤ 0.
2. **A finite set has entropy at most 0.** This is an induction on finsets. It uses `coverEntropy_union` (the entropy of a union is the max of the two entropies) and `coverEntropy_empty` (the empty set has entropy ⊥).
3. **A finite space has entropy exactly 0.** Write univ as the coercion of `Finset.univ`. Step 2 then gives entropy ≤ 0, and `coverEntropy_nonneg` gives entropy ≥ 0.
4. **The model system.** Let X = Cyc p, a copy of Fin (p+1), with the metric pulled back from ℝ through the value map. X is finite, so it is compact and discrete, and every map out of it is continuous. In particular the step i ↦ i+1 mod (p+1) and the observable i ↦ c(i) are both continuous.
5. **The orbit.** By induction on n, the n-th iterate of the step, starting from 0, has value n mod (p+1).
6. **Periodicity.** If c has period p+1, then c(n mod (p+1)) = c(n).
7. **Applying the hypothesis.** Apply the hypothesis to this system, using entropy 0 from step 3, the observable from step 4 and the start point 0. By steps 5 and 6, the averages it controls are exactly (1/N) ∑ μ(n) c(n).

## Why the hypothesis is needed
Even the single case c ≡ 1 gives M(N) = o(N), which is equivalent to the Prime Number Theorem. The full statement amounts to the Prime Number Theorem in arithmetic progressions. Mathlib proves neither of these, and neither has an elementary proof. All of the cancellation in the sums comes from the disjointness hypothesis. The dynamics only supplies a zero-entropy system that produces each periodic weight.

```lean
open Filter Topology Finset

def Result : Prop :=
  ∀ (q : ℕ) (c : ℕ → ℝ), 0 < q → Function.Periodic c q →
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ range N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * c n)
      atTop (𝓝 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim matches `Result`: for any q ≥ 1 and any real sequence c with period q, (1/N)∑_{n<N} μ(n)c(n) → 0. Nothing extra is claimed. The special cases listed (c ≡ 1, indicators of arithmetic progressions, real and imaginary parts of Dirichlet characters, Ramanujan sums) are all periodic real sequences, so they are covered. Two side remarks are fine: "c ≡ 1 is equivalent to PNT" is standard, and so is "the full statement amounts to PNT in arithmetic progressions."
- **FROM_WILD: NO.** This is a special case of the hypothesis, and it is already a theorem.
  - **Special case.** Periodic sequences are the most basic zero-entropy systems: a finite rotation Z/qZ. Plugging one finite cyclic system into Sarnak's conjecture is the textbook first example of the conjecture, not a consequence that needs its strength.
  - **Already proved.** For periodic c, the statement is equivalent to PNT in arithmetic progressions, i.e. ∑_{n≤N, n≡a (q)} μ(n) = o(N). This has been a theorem for about a century (Landau, Walfisz; Davenport's book gives it with a Siegel–Walfisz error term). In the literature, "Sarnak holds for periodic sequences" is stated as equivalent to that theorem. Proving the result does not need the conjecture's truth. The hypothesis only stands in for a known theorem that Mathlib happens not to have.
  - **Packaging.** The submission's own section "Why the hypothesis is needed" says the cancellation comes only from the hypothesis because Mathlib lacks PNT-in-APs. That is a gap in the library, not a mathematical dependence on the conjecture. The Lean work (finite systems have cover entropy 0, the cyclic orbit computation) is routine.
  - **Verdict.** This is a restatement or special case that follows from known mathematics. It is not worth keeping as a "consequence of the wild hypothesis."
- **NOVELTY: KNOWN.**
  - Search used: "Sarnak Möbius disjointness periodic sequences prime number theorem arithmetic progressions zero entropy."
  - Fei Wei's paper (results summary) says Möbius disjointness from periodic functions is equivalent to PNT in arithmetic progressions.
  - El Abdalaoui, Kułaga-Przymus, Lemańczyk and de la Rue prove Möbius disjointness for all uniquely ergodic models of finite rotations. That is a stronger theorem than this result.
  - Sarnak's original lectures name the periodic/PNT-in-APs case as the trivial instance.

Sources:
- [arXiv 2006.07646 (Wei, rigid systems ⇔ asymptotically periodic)](https://arxiv.org/pdf/2006.07646v1)
- [arXiv 1704.03506 (El Abdalaoui–Kułaga-Przymus–Lemańczyk–de la Rue)](https://arxiv.org/pdf/1704.03506v1)
- [arXiv 2202.09491 (Algom–Wang, slow decay in Möbius disjointness)](https://arxiv.org/pdf/2202.09491)
- [arXiv 1710.04039 (survey cited in hypothesis)](https://arxiv.org/pdf/1710.04039)
