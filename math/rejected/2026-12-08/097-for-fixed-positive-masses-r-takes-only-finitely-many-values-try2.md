# For fixed positive masses, λ·r³ takes only finitely many values over planar central configurations

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [097-for-fixed-positive-masses-r-takes-only-finitely-many-values-try2.lean](097-for-fixed-positive-masses-r-takes-only-finitely-many-values-try2.lean)

## Result
Fix n and positive masses m₁,…,mₙ. Call a planar configuration x a central configuration with multiplier λ when the bodies are at distinct points and, for every i, Σ_{j≠i} m_j (x_j − x_i)/|x_j − x_i|³ = λ (x_i − c), where c is the center of mass. Then the set of real numbers

λ · |x_i − x_j|³ ,

taken over all such x, all multipliers λ, and all pairs of bodies i, j, is finite.

In physical terms, a rigidly rotating relative equilibrium with angular speed ω has λ = −ω². So, for each choice of masses, the quantity ω² r³ (r is the distance between any two bodies) can take only finitely many values. This is a Kepler third law constant for the whole system: once the masses are fixed and the distance between two chosen bodies is fixed, only finitely many rotation periods are possible.

## How it follows from the hypothesis
1. (`com_eq`) If x_i = a·R(y_i) + b for a linear isometry R, then the center of mass moves the same way: c(x) = a·R(c(y)) + b. This needs Σ m_i ≠ 0, which holds because the masses are positive and n ≥ 1.
2. (`transfer`) The multiplier transforms covariantly. If x is central with multiplier λ and x = a·R(y) + b with a ≠ 0, then y is central with multiplier λ|a|³. The Newtonian side picks up a factor a/|a|³ and the right-hand side picks up a factor a. You cancel through R, which is injective.
3. (`lam_unique`) If at least two bodies exist, the multiplier is unique. Injectivity rules out every body sitting at the center of mass, and the equation at a body with x_k ≠ c pins λ down.
4. Fix a representative y and a pair (i, j). The values λ·|y_i − y_j|³ over admissible λ form a subsingleton. If i = j the value is 0. Otherwise use step 3.
5. (`main`) By the hypothesis, every central configuration x is similar to some y in a finite set S. By step 2, λ|x_i − x_j|³ = (λ|a|³)·|y_i − y_j|³, and the right side is an admissible value for y. So the whole set lies inside a finite union, over y ∈ S and the pairs i, j, of the subsingletons from step 4.

## Why the hypothesis is needed
λ·r³ is a single scalar invariant. It does not encode the shape: very different configurations can share it, so this result is not the similarity classification in other coordinates. Proving it directly would require ruling out a one-parameter family of central configurations along which ω²r³ changes continuously. That is exactly what nobody can currently exclude for n ≥ 6, and for some masses with n = 5. Such continua really do occur once one mass is allowed to be negative (Roberts' five-body example). Smale's finiteness is what lets the argument fit every central configuration into finitely many classes. The transformation law λ ↦ λ|a|³ then turns that into finiteness of the Kepler constant.

```lean
/-- `x` is a central configuration for the masses `m` with multiplier `lam`. For a rigidly
rotating relative equilibrium with angular speed `ω`, one has `lam = -ω ^ 2`. -/
def IsCCWith {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (lam : ℝ) : Prop :=
  Function.Injective x ∧ ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)

/-- Kepler-type rigidity: for fixed positive masses, the quantity `lam * r ^ 3`, where `r` is
the distance between two bodies of a planar central configuration with multiplier `lam`,
takes only finitely many values. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {c : ℝ | ∃ (x : Fin n → Plane) (lam : ℝ) (i j : Fin n),
        IsCCWith m x lam ∧ c = lam * ‖x i - x j‖ ^ 3}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English text says what `Result` says: for fixed positive masses, the set of values λ·‖xᵢ − xⱼ‖³ is finite, taken over all central configurations x, all multipliers λ and all pairs (i, j), with i = j allowed. The physical reading λ = −ω² is commentary and claims nothing extra. The edge cases are harmless. For n = 1 the only value is 0, and n = 0 is vacuous.

**From the wild part: no. The Result is the hypothesis restated, not a consequence of it.**
- λ·r³ is invariant under scaling: λ ↦ λ|a|⁻³ while r ↦ |a|r. So the whole set of values is a function on similarity classes.
- The Result also implies the hypothesis. For n ≥ 2 and positive masses, the standard identity λ = −U/I < 0 holds. Here U is the force function and I is the moment of inertia about the center of mass.
  - Scale every central configuration so that λ = −1. The Result then puts each rᵢⱼ³ in a finite set, so only finitely many distance matrices can occur.
  - In the plane, the distance matrix fixes a configuration up to isometry. So there are only finitely many classes up to similarity, which is the hypothesis.
- So Result ⇔ Hypothesis. It is Smale's 6th problem written in coordinates (the normalized mutual distances, much like Albouy–Kaloshin's and Jensen–Leykin's normalized-distance formulation), and that counts as a restatement.
- The section "Why the hypothesis is needed" says λr³ "is not the similarity classification in other coordinates". That is false. Taken jointly over all pairs (i, j), these values are exactly the normalized distances, and they pin down the shape.
- The section also says a continuum of central configurations is what would make the quantity vary. That is correct, and it is exactly the open problem. Along a connected family of critical points of U on the normalized shape sphere, U/I stays constant. So λ is fixed after normalizing and some rᵢⱼ must change. You cannot prove the Result without settling finiteness. The proof is not wrong, but the Result adds no content beyond the hypothesis.

**Novelty: not found.** One search turned up nothing that states this λ·r³ ("Kepler constant") form as a result. That is unsurprising, since it is a trivial reformulation. The underlying facts (λ = −U/I, how λ scales, normalized-distance formulations of the problem) are textbook material. Results from the search:
- [Smale's 6th problem for generic masses](https://arxiv.org/abs/2301.02305)
- [Wikipedia: Central configuration](https://en.wikipedia.org/wiki/Central_configuration)
- [Five bodies, all positive masses (2026 preprint)](https://arxiv.org/pdf/2610.16107)
- [Six bodies, Part I (2026 preprint)](https://arxiv.org/pdf/2610.23329)

**Verdict:** discard. It is the hypothesis in disguise, and its write-up wrongly claims otherwise.
