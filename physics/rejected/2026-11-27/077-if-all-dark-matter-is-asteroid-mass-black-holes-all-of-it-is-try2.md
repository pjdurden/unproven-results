# If all dark matter is asteroid-mass black holes, all of it is in lenses smaller than any visible wavelength that will last over 10^8 times the universe's current age

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-all-of-it-is-try2.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-all-of-it-is-try2.lean)

## Result

Under the hypothesis, all of the dark-matter density sits in black holes that meet two conditions at once:

1. **Smaller than visible light.** Their lensing length scale 4GM/c² (twice the Schwarzschild radius) is below 3.8 × 10⁻⁵ cm, which is 380 nm, the violet end of the visible band. So for every visible wavelength the black holes are smaller than the light they would bend. Lensing of starlight by these objects happens in the wave-optics regime, where diffraction smears out the geometric magnification.
2. **Very long-lived.** Their Hawking evaporation lifetime is more than 10⁸ times the present age of the universe. None of this dark matter will evaporate on any cosmologically relevant timescale.

Formally: the PBH mass measure gives the set {M : 2 r_s(M) < 3.8e-5 cm and τ(M) > 10⁸ t_U} the full value ρDM.

This works against the "detectable by lensing" consequence listed with the hypothesis. The same mass window that lets these black holes be all of the dark matter also puts every one of them below the optical wavelength scale.

## How it follows from the hypothesis

1. **Size bound (`rs_bound`).** For M ≤ 10²³ g, 2 r_s = 4GM/c² ≤ 4G·10²³/c² ≈ 2.67 × 10¹⁶ / 8.99 × 10²⁰ cm ≈ 2.97 × 10⁻⁵ cm, which is below 3.8 × 10⁻⁵ cm. The proof clears the c² denominator and uses the fact that 4GM is increasing in M.
2. **Lifetime bound (`life_bound`).** For M ≥ 10¹⁷ g, the Hawking lifetime is τ = 5120πG²M³/(ħc⁴).
   - M³ ≥ 10⁵¹ (`pow_le_pow_left₀`), and π > 3.
   - So 5120πG²M³ ≥ 3 · 5120 · G² · 10⁵¹ ≈ 6.84 × 10⁴⁰.
   - This is larger than 10⁸ · t_U · ħc⁴ ≈ 3.71 × 10⁴⁰.
   - Therefore τ > 10⁸ t_U.
3. **Window inclusion (`window_sub`).** Steps 1 and 2 together show the window [10¹⁷, 10²³] lies inside the set `smallLongLived`.
4. **Squeeze (`main`).** Monotonicity of the measure and the hypothesis give ρDM = pbh(window) ≤ pbh(smallLongLived). The modelling bound gives pbh(smallLongLived) ≤ pbh(univ) ≤ ρDM. So the two are equal.

## Why the hypothesis is needed

The counterexample `heavyWorld` is a valid World in which all of the dark matter is surviving PBHs, each of mass 10²⁴ g:
- Its survival axiom holds by step 2, since 10²⁴ ≥ 10¹⁷ gives a lifetime far longer than the age of the universe.
- But 4G·10²⁴/c² ≈ 2.97 × 10⁻⁴ cm, which is larger than optical wavelengths.
- So the set `smallLongLived` has measure 0, not ρDM = 1, and Result fails.

Dark matter being entirely surviving black holes is therefore not enough. The asteroid-mass window is what puts all of it below the optical-wavelength scale. The result uses the actual black-hole physics (the Schwarzschild radius and Hawking evaporation formulas), not just bookkeeping about where the mass sits.

```lean
open MeasureTheory

/-- Black-hole masses (g) whose lensing scale 4GM/c^2 = 2 r_s is below the
shortest visible wavelength (380 nm = 3.8e-5 cm) and whose Hawking lifetime
exceeds 1e8 times the present age of the universe. -/
def smallLongLived : Set ℝ :=
  {M : ℝ | 2 * schwarzschildRadius M < 38 / 10 ^ 6 ∧
    10 ^ 8 * tUniverse < lifetime M}

/-- All of the dark-matter density is held in sub-optical-wavelength black
holes that outlive the universe by a factor of 1e8. -/
def Result (w : World) : Prop :=
  w.pbh smallLongLived = ENNReal.ofReal w.ρDM
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English says what Result says and no more. Result states that the full ρDM sits in masses with 4GM/c² < 3.8×10⁻⁵ cm and lifetime above 10⁸·t_U. Since 380 nm is the shortest visible wavelength, "smaller than any visible wavelength" is the same statement. One small point: "lenses" is just a name for the 4GM/c² scale. The Lean code models no lensing at all.
- **From the wild part:** It doesn't really rest on it. Result is the hypothesis's mass interval [10¹⁷, 10²³] g run through two fixed, increasing formulas: r_s ∝ M and τ ∝ M³. It is a change of units on the hypothesis, plus endpoint arithmetic and measure monotonicity. The `heavyWorld` counterexample only shows that the upper mass bound gets used. It doesn't show that anything about "dark matter is PBHs" is doing work. The same argument works unchanged for any measure supported on that window. The lifetime part is also standard physics: once M ≥ 10¹⁷ g, τ is far beyond t_U. The model's survival axiom already assumes the black holes outlive t_U, and the result only raises that to 10⁸·t_U through arithmetic. The step that matters physically is that wave optics makes lensing undetectable. The Lean code never formalizes it, so "this works against detectable by lensing" is not proved.
- **Novelty:** This is well known. In the asteroid-mass window the Schwarzschild radius is comparable to or smaller than optical wavelengths. That is the standard reason optical microlensing (HSC) loses sensitivity below about 10⁻¹⁰–10⁻¹¹ M☉ (≈10²²–10²³ g), and why proposed fixes use shorter wavelengths or white-dwarf sources. Earlier work on femtolensing and Hawking-lifetime limits makes the same comparisons. Search used: "asteroid-mass primordial black hole microlensing wave optics Schwarzschild radius comparable to wavelength HSC".
  - Sugiyama, Kurita & Takada, wave optics and HSC PBH limits: https://arxiv.org/abs/1905.06066
  - Smyth et al., updated asteroid-mass PBH limits: https://arxiv.org/abs/1910.01285
  - Montero-Camacho et al., revisiting asteroid-mass PBH limits: https://arxiv.org/abs/1906.05950
  - How open is the asteroid-mass window, which says wave optics blocks constraints below about 10⁻¹¹ M☉: https://arxiv.org/abs/2403.03839
- **Verdict:** Not worth keeping. It is a reworded unit conversion of the mass window, and the result is textbook PBH lore.
