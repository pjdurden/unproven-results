# A sky dipole in α gives exactly one great circle with uniform elementary charge

- Hypothesis: #31 Constants of nature vary across space ([file](../../hypotheses/031-constants-of-nature-vary-across-space.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [031-a-sky-dipole-in-gives-exactly-one-great-circle-with-uniform-try3.lean](031-a-sky-dipole-in-gives-exactly-one-great-circle-with-uniform-try3.lean)

## Result

Fix c, ħ and ε₀ as positive constants and read the elementary charge in each sky direction from α = e²/(4π ε₀ ħ c). Then there is exactly one great circle of sightlines, up to the choice of its normal ±u, along which every direction gives the same elementary charge. Along every other great circle the inferred charge changes from one direction to another.

So the sky has a single preferred "equator of uniform charge". A laboratory value of e matches distant absorbers in every direction only when those absorbers lie on that one circle.

## How it follows from the hypothesis

1. (`charge_inj`) The factor 4π ε₀ ħ c is positive, α is positive on unit directions, and the square root is injective on nonnegative numbers. So equal inferred charges in two directions mean equal α in those directions.
2. (existence) Take u = d, the dipole axis. On the circle n·d = 0, α(n) = α₀ everywhere, so the charge is constant there.
3. (uniqueness, reduction) Suppose the charge is constant on the circle with unit normal v. Each unit direction n on that circle has its opposite −n on the same circle. Equal charge gives α(n) = α(−n), which means α₀A(n·d) = −α₀A(n·d). Because α₀ > 0 and A ≠ 0, this forces n·d = 0. So d is orthogonal to every unit vector orthogonal to v.
4. (`parallel_of_perp`) Let s = v·d and p = d − s v. Then |p|² = 1 − s². If 1 − s² > 0, the unit vector p/|p| is orthogonal to v, but its dot product with d is |p| > 0, which contradicts step 3. So |p|² ≤ 0, which makes p = 0 and s² = 1. Hence v = d or v = −d.

## Why the hypothesis is needed

If α is the same in every direction, as in standard physics, the inferred charge is the same everywhere. Then every great circle has uniform charge, so the uniqueness claim fails. For example, the circles with normals (1,0,0) and (0,1,0) both qualify, and neither normal is ± the other. The unique uniform circle exists only because a true dipole in α has a nonzero amplitude, so the sky does have a preferred axis.

```lean
/-- `n` is a sightline on the great circle with normal `u`. -/
def OnCircle (u n : Fin 3 → ℝ) : Prop := IsUnit3 n ∧ dot n u = 0

/-- Every sightline on the great circle with normal `u` infers the same elementary charge. -/
def UniformCharge (w : World) (u : Fin 3 → ℝ) : Prop :=
  ∀ n m, OnCircle u n → OnCircle u m → w.charge n = w.charge m

/-- There is exactly one great circle (normal determined up to sign) along which the
inferred elementary charge is uniform. -/
def Result (w : World) : Prop :=
  ∃ u, IsUnit3 u ∧ UniformCharge w u ∧
    ∀ v, IsUnit3 v → UniformCharge w v → v = u ∨ v = -u
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The core claim matches `Result`. There is one uniform-charge great circle, with its normal fixed up to ±u, and every other great circle is non-uniform, which is just the uniqueness clause restated. But the English adds a sentence that `Result` does not contain: "A laboratory value of e matches distant absorbers in every direction only when those absorbers lie on that one circle." The model has no laboratory value at all. `Result` only compares the charges inferred along two sightlines, n and m, with each other. Equality with the local lab value is never formalised. It is also not even implied: nothing in `World` links the local value to α₀, so the dipole's mean could differ from the lab value. "Preferred equator of uniform charge" is interpretation, not part of the result. Because the English claims more than the theorem says, the answer is NO.

**FROM_WILD.** Once you assume the dipole form α(n) = α₀(1 + A n·d) with A ≠ 0, `Result` is a standard fact of sphere geometry. The only great circle on which the linear function n·d is constant is the one orthogonal to d, that is, the dipole's equator. Proof steps 3–4 are this textbook lemma (antipodal symmetry, then "orthogonal to every vector orthogonal to v means parallel to v"). The elementary-charge layer is decoration. Since e = √(4π ε₀ ħ c α) is a strictly monotone function of α, "uniform e" just means "uniform α". The constants c, ħ and ε₀ play no role. The hypothesis is used only to supply a nonzero dipole with an axis, and the result just says "a dipole has an axis and an equator". That restates the hypothesis's own geometry, with no physics consequence. The "why needed" contrast with constant α is true, but all it shows is that A ≠ 0 is used.

**NOVELTY.** The dipole equator, the great circle where cos Ψ = 0 and so Δα/α = 0, is standard in this literature. Reviews write the model as Δα/α = A cos Ψ. Critics have specifically discussed the equator because it nearly splits the sample into its Keck and VLT halves, and the 2012 VLT/UVES follow-up analyses the equatorial region directly. The one-search scan found no source stating the "exactly one such circle" uniqueness explicitly. But it is an elementary consequence of the dipole form, not a new result. Overall, this is not worth keeping.

Sources:
- [Martins, review of varying constants (1709.02923)](https://arxiv.org/pdf/1709.02923)
- [Cameron & Pettitt, Bayesian reanalysis (1207.6223)](https://arxiv.org/pdf/1207.6223)
- [King et al., VLT/UVES 2012 (1202.4758)](https://arxiv.org/abs/1202.4758)
- [Updated constraints on spatial variation (1603.04498)](https://arxiv.org/pdf/1603.04498)
- [Global analysis of fundamental couplings (1701.08724)](https://arxiv.org/pdf/1701.08724)
- [Original Webb et al. paper](https://arxiv.org/abs/1008.3907)
