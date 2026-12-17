# If all dark matter is asteroid-mass black holes, it must give off Hawking radiation at between 2e-24 and 4e-6 erg per second per gram

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-it-must-give-try2.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-it-must-give-try2.lean)

## Result
The Hawking emissivity of a world is the total Hawking power per unit volume from its primordial black holes. A hole of mass M radiates power P(M) = M c² / (3 τ(M)), where τ(M) = 5120 π G² M³ / (ħ c⁴) is the frozen Hawking lifetime. The power per gram held in black holes is therefore c² / (3 τ(M)). The emissivity is

  ε(w) = ∫ c² / (3 τ(M)) dρ_PBH(M).

The result is a two-sided bound in terms of the dark-matter density:

  2 × 10⁻²⁴ ρ_DM ≤ ε(w) ≤ 4 × 10⁻⁶ ρ_DM  (erg s⁻¹ cm⁻³).

The cosmological ρ_DM is about 2 × 10⁻³⁰ g cm⁻³. With that value, the dark matter must emit Hawking radiation of at least about 4 × 10⁻⁵⁴ erg s⁻¹ cm⁻³, and its emission is also capped. Dark matter that is not made of black holes emits nothing. So under the hypothesis the dark matter cannot be completely dark, and the size of its emission is fixed to within the lifetime ratio τ(10²³)/τ(10¹⁷) = 10¹⁸.

## How it follows from the hypothesis
1. `life_pos`, `life_le`, `le_life`: for M > 0 the lifetime is positive. For M ≤ 10²³ g it is at most 1.4 × 10⁴⁴ s, using π ≤ 4. For M ≥ 10¹⁷ g it is at least 7.5 × 10²⁵ s, using π ≥ 3.
2. `power_lower`, `power_upper`: for every mass in the window [10¹⁷, 10²³] g, the power per gram c²/(3τ(M)) lies between 2 × 10⁻²⁴ and 4 × 10⁻⁶ erg s⁻¹ g⁻¹.
3. `compl_null`: the hypothesis says the window carries mass ofReal ρ_DM, and `pbh_le_DM` says the whole PBH measure is at most ρ_DM. Additivity, μ(I) + μ(Iᶜ) = μ(univ), and the fact that μ(I) is finite then force μ(Iᶜ) = 0. So almost every black hole, weighted by mass, lies in the window.
4. Lower bound: by the hypothesis, ofReal(2e-24 · ρ_DM) = ofReal(2e-24) · μ(I). This is at most ofReal(2e-24) · μ(univ), which is the integral of the constant 2e-24. By steps 2 and 3, that integral is at most the integral of c²/(3τ).
5. Upper bound: by steps 2 and 3, the integrand is at most 4e-6 almost everywhere. So ε ≤ ofReal(4e-6) · μ(univ) ≤ ofReal(4e-6) · ofReal ρ_DM, using `pbh_le_DM`.

## Why the hypothesis is needed
In `emptyWorld` (ρ_DM = 1, no black holes) the emissivity is an integral over the zero measure, so it is 0. The lower bound 2 × 10⁻²⁴ · 1 > 0 then fails. The upper bound also needs the hypothesis in general. Without it, black holes could sit just above the evaporation threshold, near 10¹⁵ g, where the power per gram is many orders of magnitude larger.

```lean
open MeasureTheory

/-- Hawking power per unit volume (erg s^-1 cm^-3) emitted by the PBH population:
a hole of mass `M` radiates `M c^2 / (3 lifetime M)`, i.e. `c^2/(3 lifetime M)` per gram. -/
def hawkingEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (cLight ^ 2 / (3 * lifetime M)) ∂w.pbh

/-- The dark matter emits Hawking radiation: its emissivity is between 2e-24 and 4e-6
erg s^-1 per gram of dark matter. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (2 / 10 ^ 24 * w.ρDM) ≤ hawkingEmissivity w ∧
    hawkingEmissivity w ≤ ENNReal.ofReal (4 / 10 ^ 6 * w.ρDM)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim, "between 2e-24 and 4e-6 erg per second per gram," is what Result says: 2e-24·ρ_DM ≤ ∫ c²/(3τ(M)) dμ ≤ 4e-6·ρ_DM. I checked the numbers by hand. At 10¹⁷ g, τ ≈ 8.4e25 s, so c²/(3τ) ≈ 3.6e-6. At 10²³ g, τ is 10¹⁸ times longer, so the value is about 3.6e-24. Both are inside the stated bounds. The surrounding text ("cannot be completely dark", "fixed to within 10¹⁸") does not add anything beyond Result.
- **From the wild part:** The result is just Hawking's formula evaluated at the two ends of the mass window. Once the measure is confined to [10¹⁷, 10²³] g, the integrand is bounded by its endpoint values. That follows from basic measure theory plus the modelling choice of τ(M). The hypothesis only places the mass inside the window. It adds no new physics, and any black hole of that mass radiates this much whether or not it is the dark matter. The lower bound is also trivial in the physical sense: a hypothesis that says "black holes exist" implies "Hawking radiation is nonzero." The lifetime formula used is photon-only and leaves out species and greybody factors. That affects the physics but not this verdict.
- **Novelty:** Hawking evaporation of asteroid-mass PBH dark matter is the standard way the low-mass edge of this window is constrained. Examples are the COMPTEL and extragalactic gamma-ray background limits, and Voyager e± limits below about 10¹⁶ g. It is reviewed in the cited source 2006.02838 (Carr et al.). Search: "Hawking radiation emission asteroid-mass primordial black holes dark matter 1e17 g gamma-ray constraint".
  - [Coogan, Morrison, Profumo, PRL 2021 (arXiv:2010.04797)](https://arxiv.org/abs/2010.04797)
  - [ADS entry](https://ui.adsabs.harvard.edu/abs/2021PhRvL.126q1101C/abstract)
  - [arXiv:2407.09724](https://arxiv.org/pdf/2407.09724)
  - [arXiv:2604.00515](https://arxiv.org/html/2604.00515v1)
  - [arXiv:2507.16244](https://arxiv.org/html/2507.16244v1)
- **Verdict:** Not worth keeping. It is a textbook consequence of Hawking's formula, and the hypothesis is only used to fix the mass range.
