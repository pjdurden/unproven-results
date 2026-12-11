# Finitely many rotation constants for planar relative equilibria

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [097-finitely-many-rotation-constants-for-planar-relative-equilib-try1.lean](097-finitely-many-rotation-constants-for-planar-relative-equilib-try1.lean)

## Result
Fix any number n of bodies with positive masses, and pick two bodies i and j. Consider every planar central configuration x together with its constant λ, meaning the Newtonian acceleration of each body equals λ times its position relative to the center of mass. Then the quantity

  λ · ‖x_i − x_j‖³

takes only **finitely many values**.

Physically, a central configuration rotating rigidly is a relative equilibrium with angular speed ω, where λ = −ω². So the Result says: once bodies i and j are put at unit distance, all planar relative equilibria of these masses together rotate at only finitely many angular speeds. It is a Kepler third law type constant ω²d³ that can take only finitely many values.

## How it follows from the hypothesis
1. If i = j, the quantity is always 0, so the set of values is finite.
2. Assume i ≠ j, so n ≥ 2. The masses are positive, so the total mass ∑ m is nonzero.
3. The center of mass is affine-equivariant. For a nonzero scalar a, a linear isometry R and a vector b, `centerOfMass m (a•R s + b) = a•R(centerOfMass m s) + b` (`com_affine`).
4. Central configurations transform under similarities. If s is a central configuration with constant μ, then a•R s + b is one too, with constant μ/|a|³. The reason is that each pairwise difference becomes a•R(s_j − s_i), its norm is multiplied by |a|, and the force sum picks up the factor a/|a|³ (`ccWith_affine`).
5. The constant is unique. In an injective configuration, body i and body j cannot both sit at the center of mass, so some position vector relative to the center of mass is nonzero. That forces two constants for the same configuration to agree (`lam_unique`).
6. Apply the Hypothesis to get a finite set S that represents every similarity class. Define g on S: g(s) is the unique constant of s times ‖s_i − s_j‖³ if s is a central configuration, and 0 otherwise.
7. Take a central configuration x with constant λ, where x = a•R s + b with s ∈ S. Inverting the similarity and using step 4 shows that s is a central configuration with constant λ/|a⁻¹|³. By step 5 this is the constant that g picks. Then g(s) = λ|a|³‖s_i − s_j‖³ = λ‖x_i − x_j‖³. So the set of values lies inside g(S), which is finite.

## Why the hypothesis is needed
Without finiteness of the similarity classes, nothing prevents a continuous family of non-similar central configurations along which λ‖x_i − x_j‖³ varies continuously. That would give infinitely many values. Ruling this out for every n and every choice of positive masses is a general finiteness statement about the polynomial equations for central configurations. It is not known beyond small n, and the Hypothesis supplies exactly this input. The rest of the argument (similarity invariance of the normalized constant and its uniqueness) only converts finitely many shapes into finitely many values.

```lean
/-- `x` is a central configuration for masses `m` with the specific constant `lam`. -/
def IsCCWith {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (lam : ℝ) : Prop :=
  Function.Injective x ∧
    ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)

/-- For positive masses and any two bodies `i`, `j`, the normalized constant
`lam * ‖x i - x j‖ ^ 3` (that is, `-ω² d³` for the relative equilibrium) takes only
finitely many values over all planar central configurations. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → ∀ i j : Fin n,
    {c : ℝ | ∃ (x : Fin n → Plane) (lam : ℝ),
      IsCCWith m x lam ∧ c = lam * ‖x i - x j‖ ^ 3}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English says that for positive masses and fixed bodies i and j, the quantity λ·‖x_i − x_j‖³ takes finitely many values over all planar central configurations. That is exactly what the Lean statement says. The case i = j is handled and gives the value 0. The ω²d³ reading is just a description. It is right up to sign (λ = −ω²) and adds nothing to the claim.
- **From the wild part: no, because the Result is essentially the Hypothesis again.**
  - **The derivation is shallow.** The Hypothesis gives finitely many similarity classes. The quantity is the same for similar configurations and is uniquely defined. A finite set has a finite image, so the set of values is finite. The open problem is used in full, and then pushed through a similarity-invariant function. The lemmas about the center of mass, how CCs transform under similarities and why λ is unique are bookkeeping.
  - **Taken over all pairs (i, j), the Result implies the Hypothesis back.** Here is the argument:
    1. Normalize so that d₁₂ = 1. The set of central configurations is then semialgebraic, so it has finitely many connected components.
    2. On a component, each λ·d_ij³ is continuous and takes finitely many values, so it is constant.
    3. For n ≥ 2, λ < 0, and in particular λ ≠ 0. So every d_ij is constant on the component.
    4. Mutual distances fix a configuration up to isometry. So there are finitely many similarity classes, which is the Hypothesis.
  - So the Result is the open problem reworded, not a new consequence of it. It is as hard as Smale's 6th problem, and the conditional argument adds nothing.
  - **The scale-invariant quantity that is already known to be finite is a different one.** It is λ·I^{3/2}. This is a critical value of U·√I on the shape sphere, so it is finite by semialgebraic Sard. Normalizing by d_ij³ instead of by the moment of inertia I is what turns the known statement into the open one.
- **Novelty.** I searched for finiteness statements about "normalized λ r³" or the angular velocity of relative equilibria. I found the usual normalized-CC finiteness literature: Albouy–Kaloshin for n = 5 and generic masses, Hampton–Moeckel for n = 4, and vortex analogues. I found nothing that states this exact reformulation. It is probably unpublished because it is just Smale's problem in another form.
- **Verdict:** not worth keeping. It is a trivial corollary that is also equivalent to the hypothesis.

Sources:
- [Finiteness of planar central configurations of five bodies with positive masses (arXiv:2610.28168)](https://arxiv.org/pdf/2610.28168)
- [arXiv:2103.08906](https://pdf.arxiv.org/pdf/2103.08906)
- [Central configurations with N heavy and k light bodies (arXiv:2109.09110)](https://arxiv.org/pdf/2109.09110)
- [Finiteness of Stationary Configurations of the Planar Four-vortex Problem II (arXiv:2111.07292)](https://arxiv.org/pdf/2111.07292)
- [Counterexample to generalized Saari's conjecture with a continuum of CCs (arXiv:0909.4904)](https://arxiv.org/pdf/0909.4904)
- [Wikipedia: Central configuration](https://en.wikipedia.org/wiki/Central_configuration)
