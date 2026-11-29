# Kepler-type law for central configurations: λ²·I³ takes only finitely many values for fixed masses

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [097-kepler-type-law-for-central-configurations-i-takes-only-fini-try2.lean](097-kepler-type-law-for-central-configurations-i-takes-only-fini-try2.lean)

## Result
Fix positive masses m₁,…,mₙ. For a central configuration x, let λ be its multiplier and let I(x) = Σ mᵢ‖xᵢ − c‖² be its moment of inertia about the center of mass c. Then λ²·I(x)³ can only take values in one finite set of reals, and that set depends only on the masses.

For a relative equilibrium rotating at angular velocity ω we have λ = −ω². So the result is a Kepler third law for rigidly rotating n-body motions: ω⁴·I³ takes only finitely many values. For two bodies this is the single value given by ω²r³ = m₁+m₂. The result says each n allows only finitely many such laws.

## How it follows from the hypothesis
1. Let `forceOn m x i` be the Newtonian force sum on body i. Suppose xᵢ = a·R(yᵢ) + b, where R is a linear isometry and a ≠ 0. Then every difference xⱼ − xᵢ equals a·R(yⱼ − yᵢ). Because the force has degree −2, `forceOn m x i = (a/|a|³) • R(forceOn m y i)` (`force_sim`).
2. Under the same map, the center of mass transforms the same way: c(x) = a·R(c(y)) + b (`com_sim`). This needs Σmᵢ ≠ 0. Hence xᵢ − c(x) = a·R(yᵢ − c(y)).
3. From step 2, I(x) = a²·I(y).
4. Suppose x is central with multiplier λ and I(x) ≠ 0. Then n > 0, so Σmᵢ > 0. Feed x into the hypothesis to get y in the finite set S and a similarity carrying y to x. Steps 1 and 2 turn the equation for x into `forceOn m y i = (λ|a|³) • (yᵢ − c(y))` for every i. To get this, cancel the nonzero scalar a/|a|³ and use that R is injective.
5. Because I(y) ≠ 0, some yᵢ₀ − c(y) ≠ 0. So the multiplier of y is unique: any μ with `forceOn m y i = μ • (yᵢ − c(y))` for all i equals λ|a|³.
6. Define `keplerVal y = μ(y)²·I(y)³`, where μ(y) is chosen with `Classical.epsilon`. By steps 3 and 5, keplerVal y = λ²|a|⁶·I(y)³ = λ²·(a²I(y))³ = λ²·I(x)³.
7. So λ²I(x)³ lies in `keplerVal '' S ∪ {0}`, which is finite because S is finite. The value 0 covers the case I(x) = 0.

## Why the hypothesis is needed
The quantity λ²I³ does not change under similarity: λ scales like |a|⁻³ and I scales like a². By the virial identity it is the square of the scale-normalized potential U·√I at the configuration. Without the hypothesis there could be a continuum of non-similar central configurations, and nothing elementary stops this invariant from taking a continuum of values along it. The proof gets finiteness of the values from finiteness of the shapes, using the scaling behaviour of the Newtonian force (steps 1 to 5) to show the invariant is well defined on each similarity class.

One caveat: real-algebraic geometry may give this finiteness without the hypothesis. A semialgebraic Sard theorem says a semialgebraic function has only finitely many critical values, and these values are critical values of the normalized potential. That theorem is not in Mathlib, and this proof does not use it.

```lean
/-- Moment of inertia of the configuration about its center of mass. -/
def inertia {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  ∑ i, m i * ‖x i - centerOfMass m x‖ ^ 2

/-- Kepler-type law: for fixed positive masses, every central configuration with
multiplier `lam` has `lam ^ 2 * I ^ 3` in one finite set of reals. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ K : Set ℝ, K.Finite ∧
      ∀ (x : Fin n → Plane) (lam : ℝ), Function.Injective x →
        (∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
            = lam • (x i - centerOfMass m x)) →
        lam ^ 2 * inertia m x ^ 3 ∈ K
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **MATCH.** The English describes the Lean `Result` correctly. For each n and positive masses m there is a finite set K ⊂ ℝ that contains lam²·I(x)³ for every injective x satisfying the CC equation with lam. Two small differences, neither of which makes the claim stronger than the Lean. First, the Lean is planar only (`Plane` = ℝ²), and the English never says the dimension. Second, the Lean quantifies over any lam satisfying the equations rather than "the" multiplier, which is harmless.

- **FROM_WILD: NO.** There are two separate reasons.
  1. **The hypothesis is used in a trivial way.** λ²I³ does not change under similarity. Once there are finitely many similarity classes, the invariant takes finitely many values. This is a direct weakening of the hypothesis, an "invariant of finitely many objects" corollary. Steps 1–5 only check that the invariant is well defined. Finite classes ⇒ finite values is bookkeeping, not mathematics.
  2. **The result is already known without the hypothesis.** The submission admits this in its own caveat. By the virial/Euler identity for the degree −1 potential, λ·I is a fixed mass-dependent multiple of −U. So λ²I³ is a constant times (U·√I)², the squared critical value of the scale-normalized potential Ũ = U·√I. Central configurations are exactly the critical points of Ũ on the shape space, which excludes collisions. Ũ is semialgebraic, since the rᵢⱼ are square roots of polynomials. A semialgebraic (or subanalytic) function has finitely many critical values (Sard plus semialgebraic triviality; see Bochnak–Coste–Roy, *Real Algebraic Geometry*, or Kurdyka et al.). So `Result` is unconditionally true by standard real-algebraic geometry, and the open Smale 6 hypothesis adds nothing. That Mathlib lacks semialgebraic Sard is a formalization gap, not a reason the hypothesis is needed.

- **NOVELTY: KNOWN.** Finiteness of the critical values of the normalized Newtonian potential is folklore in the central-configuration literature, as a consequence of algebraicity. Shub (1970) showed the set of CCs is compact and kept away from collisions, which is a related but different result. The collinear case has explicit generic counts of critical values on a fixed inertia level (arXiv 1406.6887). I didn't find a single paper stating "λ²I³ is finite-valued" as a headline theorem. That fits it being a standard remark, not a new result.

- **Verdict:** not worth keeping. It is a decorative corollary of the hypothesis, and its content is already provable without it.

Searches: "central configurations finitely many critical values normalized potential semialgebraic Sard Moeckel".

Sources:
- [Central configuration (Wikipedia)](https://en.wikipedia.org/wiki/Central_configuration)
- [Moeckel, Generic Finiteness for Dziobek Configurations (Trans. AMS 2001)](https://www.ams.org/journals/tran/2001-353-11/S0002-9947-01-02828-8)
- [arXiv 1406.6887 (critical values of collinear potential on fixed inertia level)](https://pdf.arxiv.org/pdf/1406.6887)
- [arXiv 2610.28168 (finiteness of planar 5-body CCs)](https://arxiv.org/pdf/2610.28168)
- [arXiv 2610.04136 (continuous families of CCs)](https://arxiv.org/pdf/2610.04136)
- [Springer s10569-010-9328-9](https://link.springer.com/article/10.1007/s10569-010-9328-9)
