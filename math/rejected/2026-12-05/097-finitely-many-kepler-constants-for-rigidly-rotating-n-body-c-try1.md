# Finitely many Kepler constants for rigidly rotating n-body configurations

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [097-finitely-many-kepler-constants-for-rigidly-rotating-n-body-c-try1.lean](097-finitely-many-kepler-constants-for-rigidly-rotating-n-body-c-try1.lean)

## Result
Fix n + 2 bodies (n ≥ 0) with positive masses. Take any planar central configuration x with multiplier λ. In the rigidly rotating solution it generates, λ = -ω², where ω is the angular speed. Consider the quantity λ·r³, where r = ‖x₁ - x₀‖ is the distance between bodies 0 and 1. Up to sign, this is a generalized Kepler constant ω²r³. For two bodies it is always the total mass.

**Result:** for every choice of positive masses, this quantity takes only **finitely many values** over all central configurations. Equivalently, once bodies 0 and 1 are set at unit distance, the masses allow only finitely many rotation speeds for rigidly rotating Newtonian motions.

## How it follows from the hypothesis
1. **Center of mass moves with the similarity.** For positive masses, Σmᵢ ≠ 0. If xᵢ = a·R(yᵢ) + b, then centerOfMass(x) = a·R(centerOfMass(y)) + b (`com_similar`).
2. **Relative vectors and distances scale.** xⱼ - xᵢ = a·R(yⱼ - yᵢ) (`sim_sub`), so ‖xⱼ - xᵢ‖ = |a|·‖yⱼ - yᵢ‖.
3. **The central configuration equation pulls back.** The Newtonian force sum for x equals (a/|a|³)·R(force sum for y). The right side of x's equation is (λa)·R(yᵢ - com y). Since R is injective and a ≠ 0, y satisfies the central configuration equation with multiplier λ|a|³ (`cc_pullback`).
4. **The multiplier is unique.** Bodies 0 and 1 are at distinct points, so some body is not at the center of mass. So a configuration has at most one multiplier λ (`lam_unique`).
5. **Conclusion.** The hypothesis gives a finite set S of representatives. Take any central configuration x with multiplier λ, and let y ∈ S be similar to it. By steps 2 and 3, λ‖x₁ - x₀‖³ = (λ|a|³)·‖y₁ - y₀‖³, and y satisfies the equation with multiplier λ|a|³. By step 4, each y ∈ S contributes at most one value. So the set of values lies inside a finite union of sets with at most one element each, and is finite.

## Why the hypothesis is needed
The quantity λ‖x₁ - x₀‖³ depends on the whole shape and on the multiplier, and nothing bounds the number of shapes except finiteness itself.

There is a related quantity, the multiplier times the moment of inertia raised to the 3/2 power. It is, in effect, a critical value of the normalized potential, so real-algebraic arguments can bound its values. Our quantity is different. If the central configurations of some mass vector formed a continuum, the normalized potential would stay constant along it while the ratio of r₀₁ to the size of the configuration changed. Then λr₀₁³ would sweep out an interval.

Ruling out such continua for every n and every choice of positive masses is exactly the content of the hypothesis, and it is open.

```lean
/-- The set of "Kepler constants" `lam * ‖x 1 - x 0‖ ^ 3` realized by planar central
configurations of `n + 2` bodies with masses `m`. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin (n + 2) → ℝ), (∀ i, 0 < m i) →
    {c : ℝ | ∃ (x : Fin (n + 2) → Plane) (lam : ℝ), Function.Injective x ∧
      (∀ i : Fin (n + 2), ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)) ∧
      c = lam * ‖x 1 - x 0‖ ^ 3}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The Lean `Result` says that for n+2 bodies with positive masses, the set of values λ·‖x₁−x₀‖³ is finite. The values range over all planar central configurations x (injective, with multiplier λ) and use the same force equation as the Hypothesis. The English claim says the same. The other English remarks are also correct:
  - "Up to sign this is ω²r³": in the rotating solution λ = −ω².
  - "For two bodies it is the total mass": λr³ = −M, which is correct up to sign.
  - "Equivalently, at unit distance between bodies 0 and 1 there are finitely many rotation speeds": this restates the same claim.
  - Restricting to n+2 bodies is not an overreach. It only ensures that bodies 0 and 1 exist.
- **FROM_WILD: NO.** The Result does depend on the open conjecture. For general n it is not known unconditionally. The English write-up argues correctly that semialgebraic Sard bounds λ·I^{3/2}, not λ·r₀₁³: along a hypothetical continuum of configurations, r₀₁/√I could vary. But the conjecture is used in the most trivial way possible:
  - The Hypothesis gives finitely many similarity classes.
  - λ·r₀₁³ is invariant under similarity, and each configuration has a unique λ.
  - So the set of values is the image of a finite set, which is finite.

  Steps 1–4 only check that this quantity is invariant under similarity. There is no idea in it beyond "a function of a finite set takes finitely many values." The Result is a strictly weaker special case, a projection of the conjecture. Any other similarity-invariant quantity, such as a distance ratio, angle or λ·r_ij³ for any pair, would give an equally hollow "result." The cases known unconditionally (n+2 ≤ 4, and generic or all masses for 5 bodies via Albouy–Kaloshin and recent preprints) come from known finiteness of the configurations themselves, not from this argument. Not worth keeping.
- **NOVELTY.** One standard search found nothing that states this "finitely many Kepler constants λ·r₀₁³" corollary. That is unsurprising, since it is a trivial consequence of finiteness. The search did find the related literature: Albouy–Kaloshin's generic finiteness, and 2026 preprints on 5 bodies for all positive masses and on 6 bodies outside an exceptional set.

Sources:
- [Wikipedia: Central configuration](https://en.wikipedia.org/wiki/Central_configuration)
- [Smale's 6th problem for generic masses (arXiv 2301.02305)](https://arxiv.org/html/2301.02305v2)
- [Smale's sixth problem for five bodies in the plane, Lean-formalized (arXiv 2610.13100)](https://arxiv.org/pdf/2610.13100)
- [Finiteness of planar CCs of five bodies with positive masses (arXiv 2610.28168)](https://arxiv.org/pdf/2610.28168)
- [Finiteness of planar CCs of six bodies, Part I (arXiv 2610.23329)](https://arxiv.org/pdf/2610.23329)
- [Hampton–Jensen, restricted problem](https://users-math.au.dk/jensen/papers/HamptonJensen-Restricted.pdf)
