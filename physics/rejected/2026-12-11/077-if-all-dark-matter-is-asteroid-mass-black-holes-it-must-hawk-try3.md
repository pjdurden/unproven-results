# If all dark matter is asteroid-mass black holes, it must Hawking-radiate at least 10⁻²⁷ of its mass per cosmic age

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-it-must-hawk-try3.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-it-must-hawk-try3.lean)

## Result
In any world where the hypothesis holds, the dark matter has a guaranteed minimum glow. Over one present age of the universe, Hawking emission radiates away at least a fraction 10⁻²⁷ of the dark-matter density. Here the radiated amount is today's emission rate multiplied by t_U, a linearised measure that is valid because these holes barely change mass over that time. Ordinary particle dark matter has no such floor. This floor needs all of the dark matter to sit in holes with an upper mass limit. Formally:

ofReal(ρ_DM / 10²⁷) ≤ ∫ t_U / (3 τ(M)) dρ_PBH(M).

## How it follows from the hypothesis
1. **`lifetime_pos`, `lifetime_mono`:** The lifetime τ(M) ∝ M³ is positive and increases with mass for M > 0. A hole loses mass at rate M/(3τ), so the share of its mass it radiates per cosmic age is t_U/(3τ(M)).
2. **`lifetime_top`:** Using π ≤ 4, an explicit numerical check gives 3 τ(10²³ g) ≤ 10²⁷ t_U. In fact τ(10²³ g) ≈ 8×10⁴³ s.
3. **`bound_on_window`:** By steps 1 and 2, every mass M in [10¹⁷, 10²³] g satisfies t_U/(3τ(M)) ≥ 10⁻²⁷. The lightest holes in the window radiate the most. The heaviest allowed ones radiate the least, and they still meet the floor.
4. **`main`:** Restrict the integral to the window, where the integrand is at least 10⁻²⁷. That gives at least 10⁻²⁷ times ρ_PBH([10¹⁷, 10²³]). The hypothesis says this window mass equals the whole of ρ_DM. Extending the integral back to all masses can only make it larger.

## Why the hypothesis is needed
The bound is a lower bound proportional to the full dark-matter density, so both parts of the claim matter:
- **"All of the dark matter":** Without it there may be too little PBH mass to emit anything. The world with no PBHs (`emptyWorld`) is consistent and radiates nothing, so the Result fails there. This is `needs`.
- **The 10²³ g upper limit:** Without the cap, the floor goes away. Emission per gram falls like M⁻³, so dark matter in much heavier holes would radiate far less than 10⁻²⁷. This point is an argument only; the Lean proof uses the cap in step 3 but does not formalise a heavy-hole counterexample.

The lower edge at 10¹⁷ g plays no part in this result.

```lean
open MeasureTheory

/-- Hawking emission floor: the dark-matter mass radiated in one present cosmic
age (linearised: rate `M / (3 τ(M))` per hole, times `tUniverse`) is at least
`10^-27` of the total dark-matter density. -/
def Result (w : World) : Prop :=
  ENNReal.ofReal (w.ρDM / 10 ^ 27)
    ≤ ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂w.pbh
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim matches Result. The integrand t_U/(3τ(M)) is the fraction of each hole's mass radiated in one cosmic age, and integrating it over the PBH mass-density measure gives the radiated density. So "at least 10⁻²⁷ of the dark-matter mass per cosmic age" says exactly what the formula says. The English also says plainly that the measure is linearised. The line "ordinary particle dark matter has no such floor" is commentary, not part of the claim.
- **From the wild part:** No. This is just the Hawking lifetime formula evaluated at the top of the window. The modelling assumption τ ∝ M³ makes the emitted fraction fall as mass rises, and τ(10²³ g) ≈ 8×10⁴³ s gives a fraction of about 1.8×10⁻²⁷ at the cap. The hypothesis only puts all of the measure inside [10¹⁷, 10²³] g, and the bound is then that pointwise minimum times the total. Any black hole of any origin in that mass range satisfies it, so nothing about "PBHs are all of the dark matter" does real work beyond scaling the total. The lower edge at 10¹⁷ g plays no role, and the heavy-hole counterexample for the upper cap is argued in words, not formalised. The bound is also extremely weak: at 10⁻²⁷ per cosmic age it has no observational consequence. The detectable Hawking signals (gamma rays, the 511 keV line, e⁺e⁻) come from the low-mass end, not from this floor.
- **Novelty:** Hawking emission from PBH dark matter in the asteroid-mass window is textbook material. It is the basis of the evaporation constraints that set the window's lower edge (Carr et al. reviews, Gorton & Green), of forecasts for MeV telescopes (Ray et al. 2021), and of proposals to spot Hawking signals from PBHs crossing the solar system. A floor on the emitted fraction set by the upper mass cap follows trivially from τ ∝ M³. One search; sources:
  - https://arxiv.org/abs/2406.03114
  - https://www.arxiv.org/pdf/2102.06714
  - https://arxiv.org/html/2506.14041v2
  - https://arxiv.org/pdf/1906.05950v1
  - https://arxiv.org/abs/2403.03839v1
  - https://arxiv.org/pdf/2210.01914

Verdict: don't keep it. It is a decorative use of the hypothesis on top of a known formula.
