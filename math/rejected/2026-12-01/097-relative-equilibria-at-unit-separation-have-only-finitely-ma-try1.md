# Relative equilibria at unit separation have only finitely many angular velocities

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [097-relative-equilibria-at-unit-separation-have-only-finitely-ma-try1.lean](097-relative-equilibria-at-unit-separation-have-only-finitely-ma-try1.lean)

## Result
Fix positive masses m₁, …, mₙ and two body labels i₀, j₀. Consider the real numbers `lam` for which some planar central configuration x satisfies the central configuration equations with constant `lam` and has bodies i₀ and j₀ at distance exactly 1. There are only finitely many such numbers.

For a rigidly rotating solution, `lam = -ω²`, where ω is the angular velocity. So once the size is fixed by one chosen distance, a given list of masses admits only finitely many rotation speeds, and so only finitely many periods.

## How it follows from the hypothesis
1. The hypothesis gives a finite set S of configurations. Every central configuration for the masses m is similar to some y in S: x i = a·R(y i) + b with a ≠ 0, R a linear isometry and b a translation.
2. Differences transform linearly: x j - x i = a·R(y j - y i). Therefore ‖x j - x i‖ = |a|·‖y j - y i‖.
3. The masses are positive and i₀ exists, so the total mass is nonzero. This gives centerOfMass(x) = a·R(centerOfMass(y)) + b, and so x i - centerOfMass(x) = a·R(y i - centerOfMass(y)).
4. The Newtonian force sum transforms as F_x(i) = (a/|a|³)·R(F_y(i)).
5. Substitute steps 3 and 4 into the equation F_x(i) = lam·(x i - centerOfMass(x)). Since R is injective and a ≠ 0, this gives F_y(i) = (lam·|a|³)·(y i - centerOfMass(y)) for every i.
6. ‖x i₀ - x j₀‖ = 1 forces y i₀ ≠ y j₀. So some y i differs from the center of mass of y, and then at most one scalar c can satisfy F_y(i) = c·(y i - centerOfMass(y)) for all i.
7. By step 2, |a|·‖y i₀ - y j₀‖ = 1. Hence lam = c·‖y i₀ - y j₀‖³, where c = lam·|a|³ is the unique scalar from step 6.
8. So every admissible `lam` lies in a finite union, over y in S, of images of sets with at most one element. That union is finite.

## Why the hypothesis is needed
Without finiteness, a fixed list of masses could have a continuous family of non-similar central configurations. Along such a family the normalized multiplier `lam·‖x i₀ - x j₀‖³` can vary continuously, which would give infinitely many angular velocities at unit separation. Ruling this out for every n means excluding such families, and that is the open content of Smale's sixth problem. The proof uses the hypothesis only through the finite set of representatives. The rest is the scaling law: under a similarity by factor a, the constant `lam` changes by the factor |a|⁻³.

```lean
/-- `x` is a central configuration for the masses `m` with multiplier `lam`. -/
def IsCentralConfigurationWith {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (lam : ℝ) :
    Prop :=
  Function.Injective x ∧
    ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)

/-- For positive masses, once two chosen bodies are at unit distance, only finitely many
multipliers (equivalently, angular velocities `ω` with `ω ^ 2 = -lam`) occur. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → ∀ i0 j0 : Fin n,
    {lam : ℝ | ∃ x : Fin n → Plane,
        IsCentralConfigurationWith m x lam ∧ ‖x i0 - x j0‖ = 1}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement matches Result: fixed positive masses, two fixed labels i₀ and j₀, and only finitely many multipliers lam among central configurations with ‖x i₀ − x j₀‖ = 1. The remark that lam = −ω² is interpretation and adds no claim. The case i₀ = j₀ makes the set empty, which is harmless.
- **From the wild part: no.** Result is the hypothesis rewritten through the scaling law (lam scales by |a|⁻³ under a similarity), and that law is standard. It is close to equivalent to the hypothesis:
  - If you normalize by the moment of inertia I = 1 instead, finiteness of lam is already known without any hypothesis. Central configurations are critical points of U on the level set I = const, with lam proportional to −U/I there. The critical values of a semialgebraic function form a finite set (semialgebraic Sard).
  - So the only open content in Result comes from switching the normalization to one pair distance: lam at unit d_{i₀j₀} equals c·(d_{i₀j₀}/√I)³, where c comes from a finite set.
  - Result holds for every pair (i₀, j₀). Suppose there were a continuum of non-similar central configurations. Some ratio d_{ij}/√I would have to vary along it, otherwise all distances stay proportional and the shapes are similar. Then lam would take infinitely many values for that pair, so Result would fail.
  - Because the central configurations form a semialgebraic set, infinitely many similarity classes would contain such a continuum. Result for all pairs therefore essentially gives back finiteness of similarity classes.
  - So Result is a restatement of Smale's sixth problem in "multiplier at fixed scale" form. The hypothesis is used only to supply the finite list of representatives, plus the scaling arithmetic.
  - Where finiteness is proved (n = 3, n = 4 by Hampton–Moeckel, n = 5 generically by Albouy–Kaloshin and the recent 5-body paper), Result follows directly. It adds nothing new.
- **Novelty.** One standard search found no source stating the "finitely many angular velocities at unit pair separation" form. The λ-normalized and I-normalized forms of the problem are standard; generic finiteness results are listed below. Overall it is a cosmetic reformulation, not worth keeping.

Sources:
- https://arxiv.org/html/2502.20228v1
- https://arxiv.org/pdf/1406.6887
- https://arxiv.org/html/2601.07962v1
- https://arxiv.org/pdf/2610.28168
- https://arxiv.org/pdf/2303.02853
- https://en.wikipedia.org/wiki/Central_configuration
