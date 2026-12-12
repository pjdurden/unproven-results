# Fixed masses and a fixed distance between two bodies allow only finitely many central-configuration multipliers λ

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [097-fixed-masses-and-a-fixed-distance-between-two-bodies-allow-o-try2.lean](097-fixed-masses-and-a-fixed-distance-between-two-bodies-allow-o-try2.lean)

## Result
Take n ≥ 2 bodies with positive masses m. Every planar central configuration x comes with a multiplier λ such that the Newtonian acceleration of each body equals λ times its position relative to the center of mass. Body 1 and body 2 are a fixed pair, and r₁₂ is the distance between them. Across all central configurations for these masses, the number λ·r₁₂³ takes only finitely many values.

In physical terms, central configurations are the shapes that can rotate rigidly about the center of mass, and λ sets the angular velocity of that rotation. So the result says: with the masses and the distance between two chosen bodies fixed, only finitely many values of λ, and so only finitely many rotation rates, are possible.

## How it follows from the hypothesis
1. **Translating multipliers along a similarity.** Suppose y_i = a·R(z_i) + b with a ≠ 0 and R a linear isometry. Then y_j − y_i = a·R(z_j − z_i) and ‖y_j − y_i‖ = |a|·‖z_j − z_i‖ (`diff_eq`, `norm_diff_eq`).
2. The center of mass moves the same way: c(y) = a·R(c(z)) + b. This uses Σ m_i ≠ 0, which holds because the masses are positive (`com_eq`).
3. Multiply the gravitational sum for y by |a|³. Term by term it becomes a·R applied to the sum for z (`key_div`, `hL`).
4. So if y satisfies the central configuration equations with multiplier λ, then z satisfies them with multiplier λ|a|³. Cancel the nonzero scalar a and the injective map R (`transfer`). Also λ·‖y₀ − y₁‖³ = (λ|a|³)·‖z₀ − z₁‖³.
5. **A multiplier is unique when the value is nonzero.** For a fixed z, let F(z) be the set of numbers μ·‖z₀ − z₁‖³ where μ is a multiplier for z. F(z) has at most one element. If z₀ = z₁, every element is 0. Otherwise z₀ or z₁ differs from the center of mass. Two multipliers μ₁ and μ₂ then give (μ₁ − μ₂)·(z_k − c) = 0, so μ₁ = μ₂ (`mult_unique`, `F_subsingleton`).
6. **Finiteness.** The hypothesis gives a finite set S of representatives. Every central configuration x is similar to some z ∈ S. By step 4, its value λ·r₁₂³ lies in F(z). So the set of values sits inside ⋃_{z∈S} F(z), a finite union of sets with at most one element each (`main`).

## Why the hypothesis is needed
The set of planar central configurations for fixed masses is a real semi-algebraic set. Without finiteness it could contain a continuous family of shapes that are not similar to each other. Along such a family, λ·r₁₂³ is a continuous function of the shape, and nothing makes it constant. The pair distance r₁₂ is an arbitrary scale. It is unrelated to the potential and the moment of inertia, so the usual argument that critical values of the potential are constant does not apply. Proving the Result therefore means excluding families on which this ratio changes, and no method is known for that apart from finiteness itself.

The converse does not hold in any evident way. For n = 3, fixing λ·r₁₂³ is one equation on a two-dimensional space of triangle shapes, so it does not pin down the shape. The Result follows from the hypothesis but is not just a reformulation of it.

```lean
/-- For any `n + 2 ≥ 2` positive masses, the quantity `λ · ‖x 0 - x 1‖ ^ 3`, where `λ` is
the multiplier of a planar central configuration `x`, takes only finitely many values. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin (n + 2) → ℝ), (∀ i, 0 < m i) →
    {v : ℝ | ∃ (x : Fin (n + 2) → Plane) (lam : ℝ), Function.Injective x ∧
      (∀ i : Fin (n + 2),
        ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
          = lam • (x i - centerOfMass m x)) ∧
      v = lam * ‖x 0 - x 1‖ ^ 3}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English says what the Lean `Result` says. There are n ≥ 2 positive masses (`Fin (n+2)`), the configurations are planar and injective, and the multiplier equation is the same one. The claim is that the values λ·‖x₀−x₁‖³ form a finite set. "Body 1 and body 2" means indices 0 and 1. The title says "fixed masses and a fixed distance give finitely many λ". Because rescaling a central configuration by a gives multiplier λ|a|⁻³, that is the same statement. The physical reading (λ = ω², the angular velocity squared) is correct and adds nothing to the claim.
- **FROM_WILD ,  NO:** This is a direct weakening of the hypothesis.
  - The hypothesis gives finitely many similarity classes. λ·r₁₂³ does not change under similarity: the proof's step 4 is just the scaling law λ ↦ λ|a|³.
  - The multiplier is also always unique for a given configuration, by the standard formula λ = −U/I with I > 0, so the `F_subsingleton` step is routine.
  - The Result is therefore just "a finite set has a finite image under an invariant function". The hypothesis does all the work and is only passed through this one function. By the rule, a weakening or instantiated use means NO.
  - The "why the hypothesis is needed" section is correct as far as it goes. The known semi-algebraic Sard argument only gives finitely many values of the scale-free quantity λ·I^{3/2}, not of λ·r₁₂³, so the Result is not known unconditionally for n ≥ 6, or for every mass choice when n = 5 (that case is only covered by unverified 2026 preprints). But a statement being open does not make it worth keeping. It is the hypothesis seen through one projection, and it carries no new idea.
  - The converse remark ("not just a reformulation") is true but doesn't help: a weaker statement is not a reformulation, but it is still only a corollary.
- **NOVELTY:** I searched for "finiteness central configurations multiplier lambda r_12^3 finitely many values Smale sixth problem". Nothing states this particular invariant, but it is the kind of corollary nobody would bother to publish. Related results:
  - n = 4 for all positive masses (Hampton–Moeckel)
  - n = 5 for generic masses (Albouy–Kaloshin)
  - 2026 preprints claiming n = 5 for all positive masses
- **Verdict:** Not worth keeping.

Sources:
- [Central configuration (Wikipedia)](https://en.wikipedia.org/wiki/Central_configuration)
- [Smale's 6th problem for generic masses](https://arxiv.org/abs/2301.02305)
- [Smale's sixth problem for five bodies in the plane, Lean-formalized](https://arxiv.org/pdf/2610.13100)
- [Finiteness of planar CCs of five bodies for all positive masses](https://arxiv.org/pdf/2610.16107)
- [Finiteness of planar CCs of five bodies with positive masses](https://arxiv.org/pdf/2610.28168)
