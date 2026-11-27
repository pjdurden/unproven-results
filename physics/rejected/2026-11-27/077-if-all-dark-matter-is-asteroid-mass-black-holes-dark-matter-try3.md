# If all dark matter is asteroid-mass black holes, dark matter is unstable and loses between 1e-45 and 1e-26 of its mass per second to Hawking radiation

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-dark-matter-try3.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-dark-matter-try3.lean)

## Result
Take the Hawking lifetime τ(M) = K M³. The rule dM/dt = -1/(3 K M²) is the one that gives this lifetime, so a hole of mass M loses the fraction 1/(3 τ(M)) of its mass each second. Call this the fractional evaporation rate. Add it up over the whole PBH mass distribution. The result is the rate at which the dark-matter density turns into radiation, in g cm⁻³ s⁻¹:

  ρDM · 10⁻⁴⁵ s⁻¹ ≤ ∫ dρ_PBH(M) / (3 τ(M)) ≤ ρDM · 10⁻²⁶ s⁻¹.

So dark matter as a whole behaves like a decaying species. Its effective decay lifetime is no longer than about 10⁴⁵ s and no shorter than about 10²⁶ s. The upper end of this range sits right at the scale probed by decaying-dark-matter gamma-ray searches.

## How it follows from the hypothesis
1. From the hypothesis, ρ_PBH([10¹⁷, 10²³]) = ρDM. Together with ρ_PBH(all) ≤ ρDM, this forces ρ_PBH(all) = ρDM.
2. That total is finite, so the measure of the complement of the window is ρ_PBH(all) − ρ_PBH(window) = 0. Almost every PBH, by mass, therefore lies in [10¹⁷, 10²³] g.
3. Bounds on the lifetime inside the window: using π ≤ 4 and M ≤ 10²³, 3τ(M) ≤ 3.3·10⁴⁴ ≤ 10⁴⁵. Using π ≥ 3 and M ≥ 10¹⁷, 3τ(M) ≥ 2.4·10²⁶ ≥ 10²⁶.
4. Taking reciprocals gives 10⁻⁴⁵ ≤ 1/(3τ(M)) ≤ 10⁻²⁶ for every mass in the window. By step 2, this holds almost everywhere for the PBH measure.
5. Integrate with monotonicity of the integral, almost everywhere. A constant c integrates to c · ρ_PBH(all). By step 1, that equals c · ρDM.

## Why the hypothesis is needed
The lower bound is the part that needs "all of the dark matter". If there are no PBHs, or only a small fraction of the dark matter is in them, the integrated evaporation rate is zero or as small as you like. Stable particle dark matter does not evaporate at all. In `emptyWorld` the rate is 0 while 10⁻⁴⁵ ρDM > 0, so Result fails there. The upper bound uses the lower edge of the window, and the lower bound uses both its upper edge and the fact that the total equals ρDM.

```lean
open MeasureTheory

/-- Fractional Hawking mass-loss rate (s^-1) of a black hole of mass `M`:
for `lifetime M = K M^3`, `-dM/dt / M = 1 / (3 * lifetime M)`. -/
def evapRate (M : ℝ) : ℝ := 1 / (3 * lifetime M)

/-- Rate (g cm^-3 s^-1) at which the PBH population converts mass into
Hawking radiation. -/
def massLossRate (w : World) : ENNReal :=
  ∫⁻ M, ENNReal.ofReal (evapRate M) ∂ w.pbh

/-- The dark matter decays: it loses between 1e-45 and 1e-26 of its mass
density per second to Hawking radiation. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 45) ≤ massLossRate w ∧
    massLossRate w ≤ ENNReal.ofReal (w.ρDM / 10 ^ 26)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** `Result` says ρDM·10⁻⁴⁵ ≤ ∫ 1/(3τ(M)) dρ_PBH ≤ ρDM·10⁻²⁶. Since `evapRate` = 1/(3τ) = |dM/dt|/M, the English "loses between 1e-45 and 1e-26 of its mass per second" says the same thing. "Unstable / decaying species" is only a gloss on a nonzero rate. The extra remark that the upper end "sits right at the scale probed by decaying-DM gamma-ray searches" is not in `Result`, but it is commentary rather than a claim. I checked the numbers: τ(M) ≈ 8.4·10⁻²⁶ M³ s, so 3τ ≈ 2.5·10²⁶ s at 10¹⁷ g and ≈ 2.5·10⁴⁴ s at 10²³ g. Both fit inside the stated bounds.
- **FROM_WILD ,  NO:** The proof uses only two inputs: the Hawking formula τ = K M³, which is a modelling assumption written into the `World` definitions, and the window edges [10¹⁷, 10²³] g. The steps are: the measure sits almost entirely on the window with total ρDM, 1/(3τ) is bounded on the window, so the integral is bounded by the bound times ρDM. That is just the window endpoints run through the τ ∝ M³ formula, a unit conversion of the hypothesis. The wild part ("all DM is PBHs") only supplies a normalisation constant. Any measure of total ρDM on that interval gives the same bounds, so no physics comes from the dark-matter claim. The two bounds are also 19 orders of magnitude apart, so the result has almost no content.
- **Physically it is already known:** In the literature the 10¹⁷ g lower edge of the window comes from exactly this effect. Evaporating PBHs act like decaying DM, and gamma-ray, 511 keV and INTEGRAL limits rule out lighter holes. So the "upper end" of the rate range is a known input to the window, not something new that follows from it. The lower end, about 10⁻⁴⁵ s⁻¹ (an effective lifetime of about 10⁴⁵ s), cannot be observed.
- **Search:** "primordial black hole dark matter Hawking evaporation effective decaying dark matter lifetime 10^17 g gamma-ray constraint". It found the standard evaporation constraints that set the lower edge, and recent work on whether semiclassical evaporation breaks down ("memory burden"), which would weaken those bounds. No paper frames the window as a decay-rate range in quite this way, but the content is textbook Carr et al.
- **Verdict:** Not worth keeping.

Sources:
- [Carr et al., Primordial Black Holes review (arXiv:2211.05767)](https://arxiv.org/pdf/2211.05767)
- [Updated Constraints on Primordial Black Hole Evaporation (arXiv:2302.04408)](https://ar5iv.labs.arxiv.org/html/2302.04408)
- [Laha, 511 keV line constraint (arXiv:1906.09994)](https://arxiv.org/pdf/1906.09994)
- [Thoss, Burkert, Kohri, Breakdown of Hawking Evaporation (arXiv:2402.17823)](https://ar5iv.labs.arxiv.org/html/2402.17823)
- [Chianese, Memory-burdened PBH gamma rays (arXiv:2504.03838)](https://arxiv.org/html/2504.03838v1)
