# Asteroid-mass PBH dark matter radiates less than 10^-8 of its rest energy per cosmic age through Hawking emission

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-radiates-less-than-10-8-of-its-try2.lean](077-asteroid-mass-pbh-dark-matter-radiates-less-than-10-8-of-its-try2.lean)

## Result

A black hole of mass M has Hawking power P(M) = ħc⁶ / (15360 π G² M²). This is the power that matches the frozen `lifetime` formula. Setting d(Mc²)/dt = -P gives τ = 5120 π G² M³ / (ħ c⁴), so P = Mc²/(3τ).

Define the Hawking emissivity of the dark matter as ε = ∫ P(M)/M d(pbh)(M). Here `pbh` is a mass density, so d(pbh)/M is the number density and ε is the power radiated per unit volume.

**Result:** ε ≤ 10⁻⁸ ρ_DM c² / t_U.

In words: at the present rate, Hawking radiation from all the dark matter carries off less than one part in 10⁸ of the dark matter's rest-mass energy per age of the universe.

Without the hypothesis, only the survival rule limits the population. A population of holes whose lifetimes are just above t_U radiates about ρc²/(3t_U). That is roughly 3·10⁷ times more than the bound allows. The explicit counterexample below breaks the bound by a factor of about 170.

## How it follows from the hypothesis

1. **Nothing lies outside the window.** Let W = [10¹⁷, 10²³] g. Then μ(W) + μ(Wᶜ) = μ(ℝ) ≤ ρ_DM = μ(W). Since μ(W) is finite, μ(Wᶜ) = 0. So almost every PBH, weighted by mass, has M ≥ 10¹⁷ g.
2. **Pointwise bound.** For M ≥ 10¹⁷ g, P(M)/M = ħc⁶/(15360 π G² M³) ≤ c²/(10⁸ t_U). This uses π ≥ 3, M³ ≥ 10⁵¹, and an exact rational check of the constants: ħc⁴·10⁸·t_U ≈ 3.5·10⁴⁰ ≤ 15360·3·G²·10⁵¹ ≈ 2.1·10⁴¹.
3. **Integrate.** Almost-everywhere monotonicity of the lower integral gives ε ≤ (c²/(10⁸ t_U)) · μ(ℝ).
4. **Use the dark-matter cap.** μ(ℝ) ≤ ρ_DM, so ε ≤ ρ_DM c²/(10⁸ t_U).

## Why the hypothesis is needed

Take a world where all the dark matter (ρ = 1) sits in PBHs of mass 10¹⁶ g. This world satisfies every axiom:
- The holes survive Hawking evaporation, since τ(10¹⁶ g) ≈ 8·10²² s, which is longer than t_U.
- Their mass is positive.
- Their density does not exceed ρ_DM.

Its emissivity is P(10¹⁶)/10¹⁶ ≈ c²/(2.5·10²³ s). The bound would require at most c²/(4.35·10²⁵ s), so the Result fails by a factor of about 170. The Lean proof of this step uses π ≤ 4.

Only the hypothesis's claim that all the dark matter sits at or above 10¹⁷ g rules out this lighter, brighter population.

```lean
open MeasureTheory

/-- Hawking power (erg/s) of a black hole of mass `M` grams, the power consistent
with `lifetime`: P = M c^2 / (3 * lifetime M). -/
def hawkingPower (M : ℝ) : ℝ :=
  hbar * cLight ^ 6 / (15360 * Real.pi * GNewton ^ 2 * M ^ 2)

/-- Hawking power radiated per unit volume by the PBH population:
integral of P(M)/M against the PBH mass density. -/
def hawkingEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingPower M / M) ∂w.pbh

/-- Dark matter loses less than 1e-8 of its rest energy per cosmic age to Hawking radiation. -/
def Result (w : World) : Prop :=
  hawkingEmissivity w ≤ ENNReal.ofReal (w.ρDM * cLight ^ 2 / (10 ^ 8 * tUniverse))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Result says that the integral of P(M)/M over the PBH mass density is at most ρ_DM·c²/(10⁸·t_U). The English says the same thing. Two small points. The English says "less than" but the Result says "≤". The Result is also an instantaneous rate, which the English admits with "at the present rate". Neither point adds a claim, so I count this as a match.
- **From the wild part: no.** The proof only uses the window's lower edge, M ≥ 10¹⁷ g. The bound also holds for any PBH population sitting entirely in [10¹⁷, ∞) g, whatever share of the dark matter it makes up. "All dark matter is PBHs" is used for one thing only: to push μ(Wᶜ) to zero. The bounded population and the ρ_DM cap already exist in the axioms.
- **The physics is a restatement of the lifetime formula.** P/M = c²/(3τ(M)), so the Result just says τ(10¹⁷ g) ≳ 3·10⁷·t_U. That follows from the `lifetime` formula built into the model plus some arithmetic on constants. Nothing about the dark-matter claim does any physical work.
- **The window edge was chosen for this reason.** The 10¹⁷ g lower edge of the asteroid-mass window was picked in the literature because Hawking evaporation constraints (INTEGRAL/SPI and other MeV gamma-ray limits) rule out lighter holes. So "PBHs in the window barely radiate compared with their rest energy" is the reason the window exists, not something new that follows from it.
- **The counterexample says the same.** The 10¹⁶ g counterexample shows that only the edge of the mass range matters. That edge is a modelling choice taken from known evaporation physics, not the bold claim.
- **Verdict.** This is a trivial, hand-picked consequence of the hypothesis. Not worth keeping.
- **Search.** I ran one query: "primordial black hole 1e17 g lifetime Hawking evaporation lower bound asteroid-mass window gamma-ray constraints". The results say the asteroid window's lower edge near 10¹⁷ g is set by Hawking-evaporation limits, mainly INTEGRAL/SPI. The lifetime formula τ ∝ M³ is textbook physics (Hawking 1974, Page 1976). No source states this exact 10⁻⁸ bound, but it follows directly from known results, so I rate it KNOWN.

Sources:
- [arXiv:2403.03839](https://arxiv.org/abs/2403.03839), "How open is the asteroid-mass primordial black hole window?"
- [arXiv:2406.03114](https://arxiv.org/pdf/2406.03114), "Primordial black holes: the asteroid mass window"
- [arXiv:2402.17823](https://www.arxiv.org/pdf/2402.17823)
- [arXiv:2102.06714](https://www.arxiv.org/pdf/2102.06714), on MeV telescopes and evaporating PBHs
- [arXiv:2504.03838](https://arxiv.org/html/2504.03838v2)
