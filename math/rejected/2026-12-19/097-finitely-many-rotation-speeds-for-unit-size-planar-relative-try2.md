# Finitely many rotation speeds for unit-size planar relative equilibria

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [097-finitely-many-rotation-speeds-for-unit-size-planar-relative-try2.lean](097-finitely-many-rotation-speeds-for-unit-size-planar-relative-try2.lean)

## Result
Fix positive masses m₁,…,mₙ. A central configuration with constant λ rotates rigidly as a relative equilibrium with angular velocity ω, where ω² = −λ. Let P(x) = Σᵢ Σⱼ mᵢ mⱼ |xᵢ − xⱼ|² be the mass-weighted size of the configuration (it equals 2M times the moment of inertia about the center of mass). Then the dimensionless quantity λ² P(x)³ takes only finitely many values over all planar central configurations for these masses. In physical terms, among rigidly rotating n-body motions of a given size there are only finitely many possible rotation speeds. This is a Kepler-type third law: ω² is determined by size^(3/2) up to a finite set of constants.

## How it follows from the hypothesis
1. Fix n and positive masses m. The hypothesis gives a finite set S of configurations such that every central configuration is similar to some y in S.
2. For each y, let W(y) be the set of values μ² P(y)³, where μ ranges over the constants for which y satisfies the central configuration equation. W(y) has at most one element. If P(y) = 0, every value is 0. Otherwise two bodies of y are at different points, so some body yₖ is not at the center of mass. Then μ (yₖ − c) equals a fixed vector, which determines μ (lemma `value_subsingleton`).
3. So V = ⋃_{y∈S} W(y) is finite.
4. Transfer under similarity (lemma `cc_transfer`). Suppose xᵢ = a R(yᵢ) + b with a ≠ 0 and R an isometry. Then:
   - x_j − x_i = a R(y_j − y_i), so |x_j − x_i| = |a| |y_j − y_i|.
   - Since the total mass is nonzero, the center of mass transforms the same way, c_x = a R(c_y) + b.
   - The Newtonian sum for x equals (a/|a|³) R(the sum for y).
   - Cancelling the scalar and applying the injectivity of R shows that y satisfies the equation with constant μ = λ|a|³.
   - Also P(x) = a² P(y).
5. Hence λ² P(x)³ = λ² a⁶ P(y)³ = (λ|a|³)² P(y)³, which lies in W(y) ⊆ V.

## Why the hypothesis is needed
The Result is a statement about every n and every positive mass vector. Its content is that the normalized energy levels of relative equilibria are finitely many. That is strictly weaker than finiteness of the configurations themselves, since one level could in principle contain a continuum of shapes. So the Result is not a rewording of the hypothesis.

Without the hypothesis, the only route I know is real-algebraic geometry: a Sard-type theorem for semialgebraic functions, applied to the normalized potential. Mathlib has none of that machinery. Here the finiteness of levels comes straight from the finiteness of shapes, together with the scaling law λ ↦ λ|a|³, P ↦ a²P. That scaling law is checked directly against the frozen definitions, including the center of mass and the isometry.

```lean
/-- Mass-weighted size of a configuration: `∑ᵢ ∑ⱼ mᵢ mⱼ |xᵢ - xⱼ|²`
(twice the total mass times the moment of inertia about the center of mass). -/
def pairInertia {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j, m i * m j * ‖x i - x j‖ ^ 2

/-- For fixed positive masses, the scale-free quantity `lam² · P(x)³` (equivalently
`ω⁴ · size⁶` for the rigidly rotating relative equilibrium) takes only finitely many
values over all planar central configurations. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ V : Set ℝ, V.Finite ∧
      ∀ (x : Fin n → Plane) (lam : ℝ), Function.Injective x →
        (∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
            = lam • (x i - centerOfMass m x)) →
        lam ^ 2 * pairInertia m x ^ 3 ∈ V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The main English claim says exactly what Result says: for fixed positive masses, λ²·P(x)³ takes finitely many values over all planar central configurations. The physical commentary around it is sloppy. "ω² = −λ" only makes sense when λ < 0. "ω² is determined by size^(3/2)" is wrong: the scaling is ω² ∝ size⁻³. That commentary is not part of the formal claim, so I still answer YES.
- **From the wild part.** NO. Result is a weak consequence of known mathematics, and the hypothesis only does the work of saying "finitely many shapes, so finitely many values."
  - For a central configuration, the virial identity makes λ a fixed multiple of −U/I, and P = 2M·I. So λ²P³ is a constant times U²·I. That is the square of the scale-invariant normalized potential Ũ = U·I^{1/2}.
  - Central configurations are exactly the critical points of Ũ. So Result says Ũ has only finitely many critical values.
  - Ũ is semialgebraic. A semialgebraic Sard theorem says its set of critical values is semialgebraic and has measure zero, so it is finite. This holds unconditionally for every n and every choice of masses. The author's own "Why the hypothesis is needed" section admits this route exists; it is only missing from Mathlib.
  - Lacking a formalization in Mathlib does not make a result depend on an open conjecture. What is left is the scaling law λ ↦ λ|a|³, P ↦ a²P, which is routine bookkeeping.
- **Novelty.** The facts that central configurations are the critical points of U·I^{1/2} and that critical-value counts are studied are both standard. For example, one paper counts N!/2 critical values for generic masses in the collinear case. The finiteness of critical values for semialgebraic functions is textbook real algebraic geometry. I did not find a source that states "finitely many critical values of Ũ" as a single theorem, but it is the standard argument.
- Searches run: "central configurations finitely many critical values normalized potential semialgebraic Sard". Sources: [arXiv 1810.13011](https://arxiv.org/pdf/1810.13011), [arXiv 2601.07962](https://arxiv.org/html/2601.07962v1), [arXiv 2610.28168](https://arxiv.org/pdf/2610.28168), [arXiv 2103.08906](https://arxiv.org/pdf/2103.08906), [ar5iv 1406.6887](https://ar5iv.arxiv.org/html/1406.6887), [arXiv 1508.06593](https://pdf.arxiv.org/pdf/1508.06593).
- **Verdict:** not worth keeping. Result is a corollary of known mathematics, and the conjecture is used only to stand in for a standard Sard argument.
