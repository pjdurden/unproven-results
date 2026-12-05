# All-PBH dark matter fixes the Hawking power per unit volume to within 18 decades

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [077-all-pbh-dark-matter-fixes-the-hawking-power-per-unit-volume-try2.lean](077-all-pbh-dark-matter-fixes-the-hawking-power-per-unit-volume-try2.lean)

## Result
The model's lifetime law is τ(M) = K·M³. Under that law, a black hole of mass M loses mass at the rate M/(3τ(M)), so it radiates c²/(3τ(M)) erg per second for each gram it contains. Define `hawkingPower` as the total Hawking power per unit volume of the PBH population, ∫ c²/(3τ(M)) d(pbh). If the hypothesis holds, the dark-matter density alone bounds this power from both sides:

ρ_DM · c²/(3τ(10^23 g)) ≤ hawkingPower ≤ ρ_DM · c²/(3τ(10^17 g)).

So the dark matter must glow, and it cannot glow too brightly. The model's formula gives about 3.6·10⁻⁶ erg g⁻¹ s⁻¹ at 10^17 g and about 3.6·10⁻²⁴ erg g⁻¹ s⁻¹ at 10^23 g. These numbers only illustrate the bounds and are not part of the Lean statement.

## How it follows from the hypothesis
1. `lifetime M = lifetimeCoeff · M³`, and `lifetimeCoeff > 0`. For M > 0 the lifetime is therefore positive and increasing, so the power per gram c²/(3τ(M)) is positive and decreasing in M.
2. The hypothesis gives pbh(window) = ρ_DM, and the `pbh_le_DM` axiom gives pbh(univ) ≤ ρ_DM. Together these give pbh(univ) = ρ_DM.
3. The window measure is finite, so pbh(windowᶜ) = pbh(univ) − pbh(window) = 0. This rules out every PBH outside [10^17, 10^23] g, including lighter, hotter ones that would otherwise survive.
4. Therefore 10^17 ≤ M ≤ 10^23 for pbh-almost every M. By step 1, power(10^23) ≤ power(M) ≤ power(10^17) almost everywhere.
5. Integrate. The integral of a constant c equals c·pbh(univ) = c·ρ_DM by step 2, which gives both bounds.

## Why the hypothesis is needed
In a world with no PBHs (`emptyWorld`), the Hawking power is 0. The lower bound is strictly positive, so the Result fails there. The lower bound needs all of the dark matter to be black holes.

The upper bound needs the other half of the claim: there are no PBHs outside the window. The World axioms alone allow surviving PBHs of 10^15 g or 10^16 g, and those would break the upper bound. Only the hypothesis together with `pbh_le_DM` excludes them.

```lean
open MeasureTheory

/-- Mass-independent coefficient of the Hawking lifetime law, `lifetime M = K M^3`. -/
def lifetimeCoeff : ℝ := 5120 * Real.pi * GNewton ^ 2 / (hbar * cLight ^ 4)

/-- Hawking power per gram of a black hole of mass `M` (erg g^-1 s^-1):
with `τ = K M^3`, `dM/dt = -M/(3τ)`, so the luminosity per unit mass is `c^2/(3τ)`. -/
def hawkingPowerPerGram (M : ℝ) : ℝ := cLight ^ 2 / (3 * lifetime M)

/-- Total Hawking power per unit volume (erg cm^-3 s^-1) of the PBH population. -/
def hawkingPower (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (hawkingPowerPerGram M) ∂w.pbh

/-- The dark matter's Hawking power density is pinned between the values set by
10^23 g and 10^17 g black holes. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * hawkingPowerPerGram ((10 : ℝ) ^ 23)) ≤ hawkingPower w ∧
  hawkingPower w ≤ ENNReal.ofReal (w.ρDM * hawkingPowerPerGram ((10 : ℝ) ^ 17))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Not worth keeping.**

**MATCH.** The English description matches what Result says. The two bounds are the right way round, because power per gram goes as c²/(3KM³) and so falls with mass. I redid the numbers with the given constants. K comes out at about 8.4·10⁻²⁶ s g⁻³, which gives τ(10¹⁷ g) ≈ 8.4·10²⁵ s and about 3.6·10⁻⁶ erg g⁻¹ s⁻¹ at the low end. The high end is 10¹⁸ times smaller, about 3.6·10⁻²⁴, so "18 decades" is just (10²³/10¹⁷)³. The side claim that 10¹⁵ g black holes would survive under the World rules also holds: τ ≈ 8·10¹⁹ s, which is longer than tUniverse. "The dark matter must glow" goes a little beyond the Lean statement, but it is fair commentary, not an extra claim.

**FROM_WILD.** The hypothesis is only used to say where the PBH mass distribution sits and how much of it there is. Read with pbh_le_DM, it says all the PBH mass is inside [10¹⁷, 10²³] g and the total equals ρ_DM. Result then integrates a decreasing positive function over that distribution and takes the function's values at the two endpoints as bounds. That is elementary maths. It is true of any distribution held in that interval, whatever the integrand, as long as the integrand is monotone, and it uses no physics beyond the modelling choice τ ∝ M³. Result is the hypothesis rewritten as a statement about one monotone function, not something that follows from the "dark matter is black holes" idea. The emptyWorld example only shows the hypothesis is not vacuous; it does not make the derivation depend on the wild part.

The physics is also thin. The power-per-gram law comes from a simplified lifetime formula with no greybody factors and no count of emitted particle species. A total power density across the population is not something anyone observes. The real constraints use the spectrum of particles the black holes emit: gamma rays, the 511 keV line, and similar.

**NOVELTY.** That black holes in the asteroid-mass window give off Hawking radiation, and that this radiation sets the window's lower edge near 10¹⁷ g, is standard in the literature. Gorton & Green (2024) attribute the limits below about 10¹⁷ g to Hawking evaporation. Ray et al. (2021) study how an MeV gamma-ray telescope could test PBHs as all of dark matter up to about 7·10¹⁷ g. A 2022 review says Hawking radiation seems to be the only way left to detect black holes in this window. The two-sided bound on the integral is a textbook monotonicity estimate. I found no source stating it in exactly this form, but it adds nothing.

Searches: "asteroid-mass primordial black holes dark matter Hawking radiation luminosity constraints 10^17 g lower edge window".

Sources:
- [How open is the asteroid-mass PBH window? (Gorton & Green, arXiv:2403.03839)](https://arxiv.org/html/2403.03839v2)
- [arXiv:2102.06714 (Ray et al., MeV telescope prospects)](https://arxiv.org/abs/2102.06714)
- [arXiv:2206.02672 (2022 review)](https://arxiv.org/abs/2206.02672)
- [arXiv:2506.14041 (Hawking radiation from PBHs crossing the inner solar system)](https://arxiv.org/html/2506.14041v1)
- [arXiv:2407.09724 (corrections to Hawking radiation from asteroid-mass PBHs)](https://arxiv.org/pdf/2407.09724)
