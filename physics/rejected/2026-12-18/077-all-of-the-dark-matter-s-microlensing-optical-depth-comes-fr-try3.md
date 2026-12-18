# All of the dark matter's microlensing optical depth comes from lenses smaller than a visible-light wavelength

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [077-all-of-the-dark-matter-s-microlensing-optical-depth-comes-fr-try3.lean](077-all-of-the-dark-matter-s-microlensing-optical-depth-comes-fr-try3.lean)

## Result
Write the Einstein radius as R_E(M, D)² = 4 G M D / c², where D = D_l D_ls / D_s is the effective lens distance. Take the microlensing optical depth per unit path length that comes only from black holes whose Schwarzschild radius is below 400 nm, the short edge of the visible band. If the hypothesis holds, then for every D > 0 this quantity, ∫ π R_E(M, D)² / M dρ(M), equals the universal value

  4 π G D ρ_DM / c².

The full lensing optical depth of the dark matter depends only on ρ_DM. It does not depend on how the black-hole masses are spread out. All of it is carried by lenses whose horizon is smaller than any optical wavelength. At the 1e23 g edge, r_s is about 1.5e-5 cm, roughly 150 nm. So no dark-matter lens is large enough for geometric-optics lensing of visible light, but the dark matter still produces the full optical depth that geometric optics would give.

## How it follows from the hypothesis
1. **Total mass.** The hypothesis gives pbh([1e17, 1e23]) = ρ_DM. Combined with pbh(ℝ) ≤ ρ_DM, this forces pbh(ℝ) = ρ_DM, so all of the dark matter is in black holes (`pbh_univ_eq`).
2. **Nothing outside the window.** The window has finite measure, so pbh(windowᶜ) = pbh(ℝ) − pbh(window) = 0 (`pbh_compl_window`). Almost every black hole has its mass in the window.
3. **Every window hole is sub-wavelength.** For 0 < M ≤ 1e23 g, 2GM/c² ≤ 1.49e-5 cm < 4e-5 cm (`rs_window`). Restricting to sub-wavelength lenses therefore leaves the PBH measure unchanged.
4. **Mass cancels.** For M > 0, π R_E²/M = 4πGD/c² exactly. The integrand is constant almost everywhere, because the lensing area grows linearly with mass while the number of lenses per gram falls as 1/M.
5. **Integrate.** The integral equals (4πGD/c²) · pbh(ℝ) = 4πGDρ_DM/c², using step 1.

## Why the hypothesis is needed
In the PBH-free world (`emptyWorld`) the sub-wavelength optical depth is 0, but 4πGDρ_DM/c² > 0, so the Result fails. Each part of the hypothesis does real work:
- **"All dark matter is PBHs"** gives the total mass, and so the universal value.
- **The 1e23 g upper edge** puts every lens below 400 nm. A world with all of its dark matter in 1e25 g holes would have the same total optical depth, but none of it would come from sub-wavelength lenses.

```lean
open MeasureTheory

/-- Shortest visible wavelength, cm (400 nm). -/
def violetWavelength : ℝ := 4 / 10 ^ 5

/-- Square of the Einstein radius (cm^2) of a point lens of mass `M` grams, with
effective lens distance `D = D_l D_ls / D_s` in cm. -/
def einsteinRadiusSq (M D : ℝ) : ℝ := 4 * GNewton * M * D / cLight ^ 2

/-- Microlensing optical depth per unit path length (cm^-1) contributed by black
holes whose Schwarzschild radius is smaller than a violet-light wavelength:
number density per gram `1/M` times the Einstein cross section `π R_E^2`. -/
def subWavelengthOpticalDepth (w : World) (D : ℝ) : ENNReal :=
  ∫⁻ M in {M : ℝ | 0 < M ∧ schwarzschildRadius M < violetWavelength},
    ENNReal.ofReal (Real.pi * einsteinRadiusSq M D / M) ∂w.pbh

/-- The lensing optical depth from sub-wavelength black holes already equals the
universal value `4 π G D ρ_DM / c^2`, for every lens distance. -/
def Result (w : World) : Prop :=
  ∀ D : ℝ, 0 < D → subWavelengthOpticalDepth w D =
    ENNReal.ofReal (4 * Real.pi * GNewton * D * w.ρDM / cLight ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The formal `Result` is a narrow identity. It says the integral ∫ π R_E²/M dpbh, taken over holes with r_s < 400 nm, equals 4πGDρ_DM/c². The English goes further. It says "no dark-matter lens is large enough for geometric-optics lensing of visible light, but the dark matter still produces the full optical depth that geometric optics would give." That reads the formal integral as real, observable optical depth. Nothing in the Lean says that, and the physics says otherwise: when r_s ~ λ, wave-optics diffraction suppresses magnification, so the geometric τ is not what happens. Calling it "the full lensing optical depth" is also loose, because the Result fixes only the geometric cross-section integral. The prose also says r_s < λ means a lens is too small for geometric optics. The actual criterion compares λ with the hole's size of about GM/c² (r_s/2) and involves source size, so this is a heuristic, not something the model encodes. The English says more than the Result, so the answer is NO.

**FROM_WILD.** The proof has two parts, and neither one uses anything wild.
- **Mass cancellation:** π R_E²/M = 4πGD/c². This is the standard fact that microlensing optical depth depends only on the mass density, not the mass function (Paczyński 1986). It is pure modelling and would hold for any mass function.
- **Sub-wavelength restriction:** this is just the arithmetic 2G(10²³ g)/c² ≈ 1.5×10⁻⁵ cm < 4×10⁻⁵ cm.

The hypothesis does only two things here. It sets total PBH mass equal to ρ_DM, and it supplies an upper mass cutoff. That is the same as restating "all DM is in PBHs of mass ≤ 10²³ g" in different units, as "all DM sits in objects with r_s < 400 nm," and then attaching a mass-independent textbook integral. The hypothesis is used only in a trivial, instantiated way.

**NOVELTY.** Both parts are well established.
- τ depends only on density and is independent of lens mass: Paczyński 1986, standard in every microlensing review.
- That asteroid-mass PBHs have Schwarzschild radii at or below optical wavelengths, so geometric optics fails, is the main point of Sugiyama, Kurita & Takada ([arXiv:1905.06066](https://arxiv.org/abs/1905.06066)). It is also discussed in the Subaru HSC/M31 analyses ([arXiv:1701.02151](https://arxiv.org/pdf/1701.02151), [Nature Astronomy record](https://ui.adsabs.harvard.edu/abs/2019NatAs.tmp..238N)), in Smyth et al. ([arXiv:1910.01285](https://arxiv.org/pdf/1910.01285)), and in [arXiv:2403.03839](https://arxiv.org/pdf/2403.03839). These papers note that wave effects remove optical microlensing sensitivity below about 10⁻¹¹ M☉ ≈ 2×10²² g. That is exactly why the window is unconstrained, and it contradicts the English suggestion that the full geometric τ is physically delivered.

Search: "microlensing asteroid-mass primordial black holes Schwarzschild radius comparable to optical wavelength wave optics HSC Andromeda".

**Verdict:** don't keep it. It is a textbook identity plus a unit conversion of the hypothesis, and the English oversells it.

Sources:
- [arXiv:1905.06066 – Wave optics effect on PBH optical microlensing constraints](https://arxiv.org/abs/1905.06066)
- [arXiv:1701.02151 – Microlensing constraints on PBHs with Subaru/HSC Andromeda](https://arxiv.org/pdf/1701.02151)
- [ADS – Niikura et al., Nature Astronomy 2019](https://ui.adsabs.harvard.edu/abs/2019NatAs.tmp..238N)
- [arXiv:1910.01285 – Updated constraints on asteroid-mass PBHs as dark matter](https://arxiv.org/pdf/1910.01285)
- [arXiv:2403.03839 – How open is the asteroid-mass PBH window?](https://arxiv.org/pdf/2403.03839)
