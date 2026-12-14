# Asteroid-mass PBH dark matter must lose mass to Hawking evaporation at a rate between two fixed bounds, neither of them zero

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [077-asteroid-mass-pbh-dark-matter-must-lose-mass-to-hawking-evap-try2.lean](077-asteroid-mass-pbh-dark-matter-must-lose-mass-to-hawking-evap-try2.lean)

## Result

Let M be a black hole mass in grams and τ(M) the Hawking lifetime given in the frozen statement. A hole loses mass at dM/dt = −K/M², so τ = M³/(3K), and its fractional mass-loss rate is 1/(3τ(M)). Summed over the whole PBH population, the dark matter's Hawking mass-loss rate density (g cm⁻³ s⁻¹) is

  Γ = ∫ dρ_PBH(M) / (3τ(M)).

**Result:** ρ_DM / (3τ(10²³ g)) ≤ Γ ≤ ρ_DM / (3τ(10¹⁷ g)).

So the dark matter is not conserved. It must evaporate at a nonzero rate, and that rate lies between fixed lower and upper bounds that hold for every mass distribution inside the window. With the Lean constants, τ(10¹⁷ g) ≈ 8.4×10²⁵ s and τ(10²³ g) ≈ 8.4×10⁴³ s. The fractional loss rate of the whole dark-matter density is therefore between about 4×10⁻⁴⁵ s⁻¹ and 4×10⁻²⁷ s⁻¹. Per present cosmic age, that means a fraction between about 2×10⁻²⁷ and 2×10⁻⁹ of all dark matter becomes Hawking radiation. Multiplying by c² gives the same bounds on the dark matter's Hawking power density.

## How it follows from the hypothesis

1. `lifetime_eq`, `lifetime_pos`, `lifetime_mono`: τ(M) = K·M³ with K = 5120πG²/(ħc⁴) > 0. So τ is positive and increasing for M ≥ 0.
2. `evap_bounds`: for M in [10¹⁷, 10²³], τ(10¹⁷) ≤ τ(M) ≤ τ(10²³). Since 1/(3τ) is antitone, this gives 1/(3τ(10²³)) ≤ 1/(3τ(M)) ≤ 1/(3τ(10¹⁷)).
3. The hypothesis says the window holds ρ_DM, and `pbh_le_DM` says the total is at most ρ_DM. So the PBH measure of the window's complement is ρ_DM − ρ_DM = 0 (`measure_compl`). This means almost every PBH has its mass in the window.
4. Again from the hypothesis and `pbh_le_DM`, the total PBH density is exactly ρ_DM.
5. By step 3, the integrand 1/(3τ(M)) lies almost everywhere between the two constants from step 2. Integrating those constants against a total of ρ_DM (step 4) gives both bounds (`lintegral_mono_ae`, `lintegral_const`).

## Why the hypothesis is needed

The lower bound fails in a world with no PBHs (`emptyWorld`): there Γ = 0 while ρ_DM > 0. It also fails in any world where the dark matter is something stable, or where PBHs make up only a small part of it. The upper bound fails if the dark matter sits in black holes just above the evaporation threshold, around 10¹⁵ to 10¹⁶ g, which the World structure allows. Both bounds hold only because the hypothesis puts all of ρ_DM, not just a fraction, into black holes whose masses lie in the window.

The lifetime is the photon-only formula fixed in the statement. Adding more emitted species shortens τ, which raises the true rate. So the nonzero lower bound stays conservative, while the upper bound depends on this particular formula.

```lean
open MeasureTheory

/-- Fractional Hawking mass-loss rate (s^-1) of a black hole of mass `M` grams:
with dM/dt = -K/M^2 and lifetime M^3/(3K), one has |dM/dt|/M = 1/(3 lifetime). -/
def evapRate (M : ℝ) : ℝ := 1 / (3 * lifetime M)

/-- Hawking mass-loss rate density (g cm^-3 s^-1) of the whole PBH population. -/
def massLossRate (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (evapRate M) ∂w.pbh

/-- Dark matter evaporates: its Hawking mass-loss rate is pinned between the
rates set by the window edges, and in particular is strictly positive. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM * evapRate ((10 : ℝ) ^ 23)) ≤ massLossRate w ∧
  massLossRate w ≤ ENNReal.ofReal (w.ρDM * evapRate ((10 : ℝ) ^ 17))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English text states what `Result` says. Γ = ∫ dρ_PBH/(3τ) is pinned between ρ_DM/(3τ(10²³)) and ρ_DM/(3τ(10¹⁷)), so it is nonzero. I checked the quoted figures by hand from the Lean constants and they agree. τ(10¹⁷ g) ≈ 7.16e40/8.52e14 ≈ 8.4e25 s, and the fraction lost per cosmic age is about 1.7e-9. The Lean model's evaporation threshold is about 1.7e14 g, which fits the remark about 10¹⁵–10¹⁶ g. A few parts are commentary that Lean does not prove: the c² power-density restatement, "the dark matter is not conserved", and the note on extra emitted species. They are labelled clearly and are only unit conversions or interpretation, so I accept the match. A hostile referee could still object that "dark matter is not conserved" overstates a bound of about 10⁻⁹ per Hubble time.
- **FROM_WILD: NO.** The result is the hypothesis restated through Hawking's formula. The hypothesis says every PBH has a mass in [10¹⁷, 10²³] g, and the modelling input says every BH evaporates with τ ∝ M³. The integral of a monotone function over a measure supported on an interval is then bounded by its values at the endpoints, times the total mass. That is a direct corollary. The only physics is the standard rule that black holes evaporate, which sits in the model (`lifetime`, `evapRate`) and not in the wild claim. The hypothesis does enter the proof (`emptyWorld` breaks the lower bound), but only to turn "the mass lies in the window" into "the rate lies in the window." That is the "trivial or restatement" case, so the answer is NO. The result is also physically empty. A loss of 2e-27 to 2e-9 of all dark matter per Hubble time cannot be observed, and the papers say so explicitly: evaporation is "mostly negligible" for M ≳ 10¹⁷ g. The upper bound comes from the photon-only formula, as the authors admit, so it is not robust. The standard photon-only τ is also about 10–30× too long, though that does not change the verdict.
- **NOVELTY: KNOWN.** The Hawking evaporation of asteroid-mass PBHs, the τ ∝ M³ scaling, and the fact that mass loss is negligible above 10¹⁷ g are textbook material in the PBH dark-matter literature. The evaporation flux from PBHs just below this window is in fact what sets the window's lower edge. I found no paper that states this exact pair of bounds, but it is a one-line consequence of known results, not a new finding.
- Search run: "asteroid-mass primordial black hole dark matter Hawking evaporation mass loss rate 10^17 g lifetime". Sources: [arXiv:2503.21005](https://arxiv.org/abs/2503.21005), [arXiv:2406.09483](https://arxiv.org/pdf/2406.09483), [arXiv:2409.01934](https://arxiv.org/pdf/2409.01934), [arXiv:2101.01921](https://arxiv.org/pdf/2101.01921), [arXiv:2206.07071](https://arxiv.org/pdf/2206.07071), plus Carr et al. review [arXiv:2006.02838](https://arxiv.org/abs/2006.02838) (cited in the hypothesis).
- **Verdict:** don't keep it. The Lean result is correct, but it rests on the modelling assumptions and is too trivial to be a finding.
