# Baryonic mass alone fixes, to ten percent in σ⁴, the hottest isothermal gas a galaxy can hold with finite mass

- Hypothesis: #78 Gravity changes at low acceleration ([file](../../hypotheses/078-gravity-changes-at-low-acceleration.md), [Lean](../../formal/H078.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [078-baryonic-mass-alone-fixes-to-ten-percent-in-the-hottest-isot-try2.lean](078-baryonic-mass-alone-fixes-to-ten-percent-in-the-hottest-isot-try2.lean)

## Result

Surround a galaxy with thin isothermal gas of one-dimensional thermal speed σ (σ² = kT/m). The gas is in hydrostatic equilibrium in the galaxy's actual gravity, and its own weight is neglected. Its density obeys ρ' = -ρ g/σ², where g = v²/r is the acceleration measured by the rotation curve.

There is one constant A, the same for every galaxy, with 9A/G between 1.0e-10 and 1.5e-10 m/s². For every galaxy of total baryonic mass M, and every such atmosphere:

- if σ⁴ < A M, the gas outside any radius has finite mass, so the galaxy can hold it;
- if σ⁴ > 1.1 A M, the gas outside any radius has infinite mass, so no finite atmosphere at that temperature is in equilibrium.

So there is a ceiling temperature, located to ten percent in σ⁴, that scales as the square root of the visible mass. It does not depend on the galaxy's size, its shape, or the gas density. For 10¹¹ solar masses and ionized gas it is about one million kelvin.

In Newtonian gravity with finite total mass the potential levels off at infinity. The density of isothermal gas then tends to a positive constant, and no temperature gives a finite atmosphere.

## How it follows from the hypothesis

1. **Accelerations become small.** Dark mass is at most 10% of baryonic mass, and baryonic mass is finite. The Newtonian acceleration x = G M_enc/r² is therefore positive at large r and tends to 0.
2. **Speed band.** The deep limit law x ~ √(a₀x), put into the orbit equation, gives v⁴ = Q(r) a₀ G M_enc with Q → 1. With the dark matter cap, the asymptotic speed V satisfies a₀GM ≤ V⁴ ≤ 1.1 a₀GM (`speed_band`).
3. **Weighted density.** Hydrostatic equilibrium gives (ρ rᵖ)' = (ρ rᵖ/r)(p - v²/σ²) for every real p (`deriv_weight`).
4. **Cold side.** If 3σ² < V², choose p with 3 < p < V²/σ². Beyond some radius ρ rᵖ decreases, so r²ρ ≤ C r^(2-p). This is integrable because 2 - p < -1 (`finite_of`).
5. **Hot side.** If 3σ² > V², take p = 3. Beyond some radius ρ r³ increases, so r²ρ ≥ c/r with c > 0. Its integral diverges logarithmically (`infinite_of`).
6. **Combination.** The switch is at 9σ⁴ = V⁴. Step 2 turns this into a condition on baryonic mass alone, with A = G a₀/9. The window on a₀ gives the window on A.

The lemma `exists_atm` shows that such an atmosphere exists at every temperature whenever the rotation curve is continuous, so the result is not empty.

## Why the hypothesis is needed

A flat rotation curve alone gives each galaxy some ceiling temperature, but nothing ties that ceiling to visible mass.

The counterexample `wHalo` is a Newtonian world (law = id). All its galaxies have the same baryonic mass, and galaxy i has a dark halo of mass (i+1) r. Every modelling assumption holds and every curve is flat. However, V² = G(i+1), so galaxies 0 and 1 have ceilings in σ⁴ that differ by a factor of 4. No single constant A fits both, even with the 10% tolerance and whatever numerical window is put on A.

The proof uses two wild clauses for the scaling: the deep low-acceleration law and the near absence of dark matter. It uses the measured range of a₀ for the size of A.

```lean
/-- `ρ` is the density of a thin isothermal gas with one-dimensional thermal speed `σ`
(`σ² = k T / m`, pressure `σ² ρ`) in hydrostatic equilibrium in the true gravity of
galaxy `i`, whose acceleration at radius `r` is `v² / r`. The gas self-gravity is neglected. -/
def Atmosphere (w : World) (i : ℕ) (σ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    0 < ρ r ∧ HasDerivAt ρ (-(ρ r * ((w.v i r) ^ 2 / r) / σ ^ 2)) r

/-- The gas outside radius `R` has finite mass (the constant factor `4π` is dropped). -/
def FiniteOutside (ρ : ℝ → ℝ) (R : ℝ) : Prop :=
  MeasureTheory.IntegrableOn (fun r : ℝ => r ^ 2 * ρ r) (Set.Ioi R)

/-- One universal constant `A` fixes, from the total baryonic mass `M` alone, the
temperature above which no galaxy can hold an isothermal atmosphere of finite mass. -/
def Result (w : World) : Prop :=
  ∃ A : ℝ, w.G * (1.0e-10 : ℝ) / 9 ≤ A ∧ A ≤ w.G * (1.5e-10 : ℝ) / 9 ∧
    ∀ (i : ℕ) (M : ℝ), Filter.Tendsto (w.Mb i) Filter.atTop (nhds M) →
      ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ → ℝ, Atmosphere w i σ ρ →
        (σ ^ 4 < A * M → ∀ R : ℝ, 0 < R → FiniteOutside ρ R) ∧
        (11 / 10 * (A * M) < σ ^ 4 → ∀ R : ℝ, 0 < R → ¬ FiniteOutside ρ R)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Verdict:** not worth keeping as a new result. It is a known finite-mass threshold with the standard MOND mass–speed relation substituted into it. I did not find the combined formula σ⁴ = G M a₀/9 for test gas written out anywhere. KNOWN is my judgement that it follows in one line from two published results.

**MATCH**
- The core claim agrees with `Result`:
  - one constant A for all galaxies, with 9A/G in [1.0e-10, 1.5e-10];
  - finite outer mass for σ⁴ < A M;
  - infinite outer mass for σ⁴ > 1.1 A M;
  - both for every R > 0 and every atmosphere.
- The "one million kelvin" figure is right. For 10¹¹ solar masses, a₀ = 1.2e-10 and mean particle weight about 0.6, I get about 1.0e6 K.
- Some of the English goes beyond `Result`, but it is commentary or credited to separate lemmas:
  - `Result` does not assert that an atmosphere exists. That is left to `exists_atm`, so "can hold it" means only that the outer mass is finite.
  - The Newtonian comparison and `wHalo` are not part of `Result`.
  - "Does not depend on shape" is loose, because the model uses only enclosed mass in a spherical-type law.
  - "To ten percent" is the width of the gap once A is fixed. A itself is known only to within a factor of 1.5.

**FROM_WILD**
- The existence of some ceiling for each galaxy is not wild. It follows from the `flat` assumption plus hydrostatic equilibrium, with the switch at V² = 3σ².
- The wild part is one A for all galaxies, set by baryonic mass alone and with the stated size. That needs V⁴ ≈ a₀GM, which comes from the deep-MOND limit, the dark-mass cap and the a₀ window.
- `wHalo` satisfies every modelling assumption. Its galaxies have equal baryonic mass but ceilings in σ⁴ that differ by a factor of 4, so `Result` fails there. The hypothesis is therefore doing real work.
- The wild content is only the baryonic Tully–Fisher relation. The gas adds standard mathematics. The clauses `law x ≥ x` and `law x / x → 1` do not appear in the outlined argument.

**NOVELTY**
1. **The threshold is published.** The paper at arXiv:1701.01442, on cosmological coronae and spiral galaxies, treats an isothermal corona in a logarithmic potential.
   - It defines a = (V_d/c_s)² = 3T_vir/T.
   - It says "a more stringent limit comes from requiring a finite total mass", giving a > 3, or T < T_vir. This is exactly V² > 3σ².
   - It notes that hotter solutions need truncation and outside confinement, which is the "hot side" here.
   - I read this through an automated extract of the ar5iv page, not the PDF.
2. **The mass scaling is standard MOND.** V⁴ = a₀GM is built into the force law (arXiv:1107.2934). Substituting it into V⁴ = 9σ⁴ gives σ⁴ = G M a₀/9.
3. **The self-gravitating version is long known.** MOND isothermal spheres have finite mass, with mass proportional to σ⁴, or temperature squared (Milgrom 1984, as described in later papers). The review arXiv:2501.17006 gives σ⁴ = (4/81) G M a₀. The coefficient differs from 1/9 because there the gas supplies the gravity.

**Searches:** eight web searches covered:
- MOND isothermal atmospheres and finite mass;
- Milgrom 1984;
- tracers in logarithmic potentials with V² > 3σ²;
- hot-halo temperature against baryonic mass;
- the β > 3 mass divergence;
- deep-MOND virial relations;
- non-self-gravitating MOND coronae.

**Not checked:** the PDFs of arXiv:2409.13329 (gas around central galaxies in MOND) and arXiv:2012.11412 (deep-MOND polytropes) could not be read. Either might contain the combined formula.

**Sources:**
- [arXiv:1701.01442 (ar5iv)](https://ar5iv.labs.arxiv.org/html/1701.01442)
- [arXiv:2501.17006](https://arxiv.org/html/2501.17006v1)
- [arXiv:1107.2934](https://arxiv.org/html/1107.2934v2)
- [arXiv:astro-ph/9907326, cites Milgrom 1984](https://arxiv.org/pdf/astro-ph/9907326)
- [arXiv:astro-ph/0212293](https://arxiv.org/pdf/astro-ph/0212293)
- [arXiv:2409.13329, not readable](https://arxiv.org/pdf/2409.13329)
- [arXiv:2012.11412, not readable](https://arxiv.org/pdf/2012.11412)
