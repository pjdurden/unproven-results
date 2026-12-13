# If all dark matter is asteroid-mass black holes, it loses between 1e-46 and 1e-26 of its mass per second to Hawking radiation

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-it-loses-bet-try2.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-it-loses-bet-try2.lean)

## Result

Every black hole loses mass to Hawking radiation. In this model the lifetime grows as τ(M) ∝ M³, so a hole of mass M loses mass at the rate dM/dt = -M/(3τ(M)). For a population of primordial black holes (PBHs), the total mass-loss rate per unit volume is

Γ = ∫ 1/(3 τ(M)) dρ_PBH(M)   (g cm⁻³ s⁻¹).

If all dark matter is PBHs with masses between 1e17 g and 1e23 g, then

ρ_DM · 10⁻⁴⁶ s⁻¹ ≤ Γ ≤ ρ_DM · 10⁻²⁶ s⁻¹.

This has two consequences:
1. **Dark matter is not inert.** It must lose mass to Hawking radiation at a rate that is strictly positive and at least a fixed fraction of its density.
2. **It is almost perfectly stable.** Over the present age of the universe (4.35e17 s), it loses at most about 4e-9 of its mass.

On their own, the `World` axioms only say that every surviving hole has τ ≥ t_universe. That gives Γ ≤ ρ_DM/(3 t_universe) ≈ 8e-19 ρ_DM s⁻¹. The hypothesis tightens this by about eight orders of magnitude. The lower bound does not follow from the `World` axioms at all.

## How it follows from the hypothesis

1. **Rewrite the lifetime.** lifetime M = π·K·M³, with K = 5120 G²/(ħ c⁴) ≈ 2.68e-26 s g⁻³ (`lifetime_eq'`).
2. **Bound the lifetime at the window edges.**
   - For M ≥ 1e17 g, using π > 3: 3·lifetime M ≥ 9K·1e51 ≥ 1e26 s (`three_lifetime_lower`).
   - For 0 ≤ M ≤ 1e23 g, using π ≤ 4: 3·lifetime M ≤ 12K·1e69 ≤ 1e46 s (`three_lifetime_upper`).
3. **Bound the rate at each mass.** Taking reciprocals, every mass in [1e17, 1e23] g loses between 1e-46 and 1e-26 of its mass per second (`rate_lower`, `rate_upper`).
4. **Show nothing lies outside the window.** By the hypothesis, the window holds PBH density ρ_DM. The axiom `pbh_le_DM` caps the total at ρ_DM. Additivity over the window and its complement then gives the complement measure zero, so almost every PBH mass is in the window.
5. **Lower bound on Γ.** The integrand is at least 1e-46 times the window's indicator at every mass. That indicator integrates to 1e-46 · pbh(window), and by the hypothesis pbh(window) = ρ_DM.
6. **Upper bound on Γ.** By step 4, the integrand is at most 1e-26 almost everywhere. So Γ ≤ 1e-26 · pbh(univ) ≤ 1e-26 · ρ_DM, using `pbh_le_DM`.

## Why the hypothesis is needed

`needs` uses `emptyWorld`, which has no black holes. There Γ = 0, so the lower bound ρ_DM·1e-46 > 0 fails.

Other worlds also satisfy every `World` axiom but break the result:
- **Holes too heavy:** if all the dark matter is in 1e25 g holes, they radiate too slowly and the lower bound fails.
- **Holes too light:** if all the dark matter is in holes of about 3e15 g, their lifetime is just above t_universe. They survive, but they radiate fast enough to break the upper bound.

Only the [1e17, 1e23] g window keeps Γ between the two bounds.

```lean
open MeasureTheory

/-- Hawking mass-loss rate per gram (s^-1) of a black hole of mass `M`:
since lifetime scales as M^3, dM/dt = -M / (3 * lifetime M). -/
def massLossRatePerGram (M : ℝ) : ℝ := 1 / (3 * lifetime M)

/-- Total Hawking mass-loss rate density of the PBH population, g cm^-3 s^-1. -/
def evapRate (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (massLossRatePerGram M) ∂w.pbh

/-- The dark matter loses mass to Hawking radiation at a rate between
1e-46 and 1e-26 of its density per second. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 46) ≤ evapRate w ∧
    evapRate w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 26)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**1. MATCH**

- The headline sentence matches `Result`: ρ_DM·1e-46 ≤ ∫ 1/(3τ) dpbh ≤ ρ_DM·1e-26.
- The prose then claims more than `Result` proves:
  - **"Only the [1e17, 1e23] g window keeps Γ between the two bounds"** is false inside the model. The bounds are loose. At 1e17 g, 1/(3τ) ≈ 4e-27 s⁻¹, so holes somewhat lighter than 1e17 g still meet the upper bound. At 1e23 g, 1/(3τ) ≈ 4e-45 s⁻¹, so holes somewhat heavier than 1e23 g still meet the lower bound. Mixtures from outside the window also work. The result is one-directional, not a characterisation.
  - **"Dark matter is not inert … must lose mass"** treats the model's `ρDM` as physical dark matter. That is only true if you grant the toy lifetime formula.
  - **"Almost perfectly stable, loses at most ~4e-9"** multiplies an instantaneous rate by t_universe. Neither `Result` nor any lemma proves this.
- Because of these extra claims, the answer is NO under the "no more" criterion.

**2. FROM_WILD**

- `Result` is the hypothesis pushed through a fixed, monotone modelling formula. The hypothesis puts the mass in [1e17, 1e23]. The model defines τ = 5120πG²M³/(ħc⁴). So 1/(3τ) lies between 1/(3τ(1e23)) and 1/(3τ(1e17)), with slack for π between 3 and 4. That is a restatement of the mass window in units of evaporation rate.
- Nothing about dark matter being PBHs does any work beyond "the measure is supported on an interval." Any measure supported on that interval gives the same bound, whatever it means physically. The lower bound needs ρ_PBH = ρ_DM, but that is literally the hypothesis restated.
- The physics content is entirely in the modelling assumption, the photon-only geometric-optics Hawking lifetime. That formula is also numerically off for real emission spectra: the greybody factors and number of emitted species change the prefactor by orders of magnitude. So even the specific exponents (1e-26 and 1e-46) are artefacts of the toy constant.
- Use of the hypothesis is therefore trivial or restating, so the answer is NO.

**3. NOVELTY**

- Hawking mass-loss rates for PBHs in the asteroid-mass window are textbook material: Page 1976; Carr, Kohri, Sendouda & Yokoyama reviews. The lower edge of the window around 1e17 g is itself defined by evaporation-rate constraints.
- The τ ∝ M³ scaling and the lifetimes are routinely quoted. For example, asteroid-mass PBHs are described as living hundreds to millions of times the age of the universe.

**Verdict:** not worth keeping. It is a unit conversion of the mass window through a toy Hawking formula, and the prose oversells it.

Search: "primordial black hole dark matter 1e17 1e23 g Hawking evaporation lifetime mass loss rate asteroid-mass window"

Sources:
- [How open is the asteroid-mass primordial black hole window? (arXiv:2403.03839)](https://arxiv.org/html/2403.03839v2)
- [Updated Constraints on Asteroid-Mass PBHs as Dark Matter (arXiv:1910.01285)](https://arxiv.org/pdf/1910.01285)
- [Direct Detection of Hawking Radiation from Asteroid-Mass PBHs (PRL 126, 171101)](https://ui.adsabs.harvard.edu/abs/2021PhRvL.126q1101C/abstract)
- [Primordial black holes review (arXiv:2502.13332)](https://arxiv.org/pdf/2502.13332)
- [arXiv:2402.17823](https://www.arxiv.org/pdf/2402.17823)
- [arXiv:2102.06714](https://www.arxiv.org/pdf/2102.06714)
- [arXiv:2406.09483](https://arxiv.org/pdf/2406.09483)
- [arXiv:2410.17544](https://arxiv.org/pdf/2410.17544)
- [arXiv:2506.14041](https://arxiv.org/html/2506.14041v2)
- [arXiv:2605.26204](https://arxiv.org/pdf/2605.26204.pdf)
