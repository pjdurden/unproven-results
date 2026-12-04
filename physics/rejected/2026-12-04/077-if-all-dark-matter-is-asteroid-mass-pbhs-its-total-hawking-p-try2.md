# If all dark matter is asteroid-mass PBHs, its total Hawking power per unit volume is bounded above and below by the values at the window edges

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-pbhs-its-total-hawking-p-try2.lean](077-if-all-dark-matter-is-asteroid-mass-pbhs-its-total-hawking-p-try2.lean)

## Result
Take a black hole of mass M with the Hawking lifetime τ(M) used here. Its mass loss obeys dM/dt = -A/M², so τ = M³/(3A). It therefore radiates power P(M) = Mc²/(3τ(M)). PBHs of mass M make up mass density dρ, so they number dρ/M per unit volume. The dark matter's total Hawking power per unit volume is then

  ε = ∫ c²/(3τ(M)) dρ_PBH(M).

**Result:** if all dark matter is made of PBHs, ε is bounded on both sides:

  ρ_DM · c²/(3τ(10^23 g)) ≤ ε ≤ ρ_DM · c²/(3τ(10^17 g)).

This has two consequences:
- **The dark matter must glow.** It cannot be completely dark. Every gram of it gives off at least c²/(3τ(10^23 g)) of Hawking power. With the constants above, τ(10^23 g) ≈ 8×10^43 s, so this is about 4×10^-24 erg s^-1 per gram.
- **The glow has a ceiling.** Every gram gives off at most c²/(3τ(10^17 g)). Here τ(10^17 g) ≈ 8×10^25 s, so this is about 4×10^-6 erg s^-1 per gram. A detected dark-matter Hawking glow above this level would rule out the hypothesis.

The lifetimes and per-gram rates in the two bullets are worked out from the constants by hand. The Lean result states the bounds in terms of `lifetime` and does not prove these numbers.

## How it follows from the hypothesis
1. **Lifetime grows as M³.** τ(M) = K·M³ with K = 5120πG²/(ħc⁴) > 0. So τ is positive and increasing for positive masses.
2. **Per-gram power falls as the mass rises.** For M in [10^17, 10^23], the per-gram rate c²/(3τ(M)) lies between its values at 10^23 g and at 10^17 g. This uses step 1 and cross-multiplying positive denominators.
3. **No PBH mass sits outside the window.** The hypothesis gives pbh(window) = ρ_DM. The world's axioms give pbh(window) + pbh(windowᶜ) = pbh(univ) ≤ ρ_DM. Since ρ_DM is finite, pbh(windowᶜ) = 0. So almost every PBH (weighted by mass) has its mass inside the window.
4. **Upper bound.** By step 2, the integrand is almost everywhere at most the 10^17 g rate. So ε ≤ rate(10^17)·pbh(univ) ≤ rate(10^17)·ρ_DM.
5. **Lower bound.** By step 2, the integrand is almost everywhere at least the 10^23 g rate. So ε ≥ rate(10^23)·pbh(univ) ≥ rate(10^23)·pbh(window) = rate(10^23)·ρ_DM. This last equality is where "all of the dark matter" is used.

## Why the hypothesis is needed
Without the hypothesis, a world can satisfy every axiom and have no PBHs at all (`emptyWorld`). Its Hawking power is zero, so the lower bound fails. The lower bound turns the claim that the dark matter consists entirely of black holes into a guaranteed, nonzero glow.

The upper bound also depends on the hypothesis. A world whose dark matter is 10^15 g black holes is allowed by the axioms, because their lifetime of about 10^20 s is longer than the age of the universe. Its per-gram rate is about 10^6 times the ceiling. This second counterexample is not formalised; `needs` uses only `emptyWorld`.

```lean
open MeasureTheory

/-- Hawking power per gram (erg s^-1 g^-1) emitted by black holes of mass `M`:
P(M)/M = c^2 / (3 τ(M)). -/
def hawkingRate (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Total Hawking power per unit volume emitted by the PBH population. -/
def hawkingEmissivity (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingRate M) ∂w.pbh

/-- The dark matter's Hawking emissivity lies between the per-gram rates at
1e23 g and at 1e17 g, multiplied by the dark-matter density. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * hawkingRate ((10 : ℝ) ^ 23)) ≤ hawkingEmissivity w ∧
  hawkingEmissivity w ≤ ENNReal.ofReal (w.ρDM * hawkingRate ((10 : ℝ) ^ 17))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English bounds are the same as Result: ρ_DM·c²/(3τ(10^23)) ≤ ε ≤ ρ_DM·c²/(3τ(10^17)), with ε = ∫ c²/(3τ(M)) dρ_PBH. The text says plainly that the numbers are worked by hand and not proved in Lean. I checked them: τ(10^23 g) ≈ 8.4×10^43 s gives about 3.6×10^-24 erg s⁻¹ g⁻¹, and τ(10^17 g) ≈ 8.4×10^25 s gives about 3.6×10^-6 erg s⁻¹ g⁻¹. Both agree with the stated values. The P = Mc²/(3τ) derivation is also right. "No more than Result" holds.
- **FROM_WILD.** The answer is NO.
  - **The result is a restatement of the hypothesis.** Strip it down and you get one fact: if a measure of total mass ρ sits on [a, b], the integral of a decreasing positive function f lies between ρ·f(b) and ρ·f(a). That is known mathematics. The hypothesis only supplies "the measure sits on the window with full mass", and it is used in exactly that instantiated way. Nothing beyond the hypothesis's own statement is needed.
  - **The physics comes from the model.** "The dark matter must glow" comes from the modelling choice to give every black hole a Hawking rate via `hawkingRate`/`lifetime`. It does not come from anything wild about asteroid-mass PBHs. Any PBH population on any compact mass interval gives the same kind of bound.
  - **The upper bound is weak.** It amounts to "Hawking power goes down as mass goes up" plus "the measure ignores masses below 10^17 g". The 10^15 g counterexample is not formalised, and `needs` uses only `emptyWorld`. That only shows the lower bound fails when there are no PBHs, which is trivially true.
  - **The "glow" is just the definition of a black hole.** A lower bound of about 4×10^-24 erg s⁻¹ g⁻¹ is the Hawking flux restated. It adds no constraint or prediction you can test.
- **NOVELTY.** This is KNOWN. Hawking emission from asteroid-mass PBHs is the standard way the lower edge of the window is set: gamma-ray and MeV limits near 10^17 g, plus planned MeV telescopes aimed at that emission. The literature already treats the "glow" from PBH dark matter, scaled by ρ_DM and computed for each mass, as the main observable.
  - Search: "Hawking evaporation constraints asteroid-mass primordial black holes 1e17 g gamma-ray dark matter emission".
  - Relevant papers: Coogan, Morrison & Profumo, PRL 126, 171101 (2021), and Ray, Laha, Muñoz & Caputo (MeV telescope projections). Berteaud et al. (INTEGRAL/SPI, 16 years of data) set limits up to about 4×10^17 g, per the search summary. The search result was not linked to the paper, so it is not in the sources below.
- **Verdict.** Not worth keeping. It is a near-tautology: the mean of a monotone function lies between its endpoint values, wrapped around a well-known physics fact.

Sources:
- [Direct Detection of Hawking Radiation from Asteroid-Mass PBHs (arXiv:2010.04797)](https://arxiv.org/abs/2010.04797)
- [PRL abstract (ADS)](https://ui.adsabs.harvard.edu/abs/2021PhRvL.126q1101C/abstract)
- [arXiv:2102.06714](https://www.arxiv.org/pdf/2102.06714)
- [arXiv:2402.17823](https://www.arxiv.org/pdf/2402.17823)
- [arXiv:2504.03838](https://arxiv.org/html/2504.03838v2)
