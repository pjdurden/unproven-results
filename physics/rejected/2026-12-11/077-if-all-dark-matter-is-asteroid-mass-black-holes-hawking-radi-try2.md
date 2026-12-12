# If all dark matter is asteroid-mass black holes, Hawking radiation removes less than 10⁻⁸ of it per cosmic age

- Hypothesis: #77 All dark matter is asteroid-mass black holes ([file](../../hypotheses/077-all-dark-matter-is-asteroid-mass-black-holes.md), [Lean](../../formal/H077.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [077-if-all-dark-matter-is-asteroid-mass-black-holes-hawking-radi-try2.lean](077-if-all-dark-matter-is-asteroid-mass-black-holes-hawking-radi-try2.lean)

## Result
Suppose all dark matter is black holes of 10¹⁷ to 10²³ g. Then the dark matter's total Hawking emission is tiny: over one present age of the universe it removes less than one part in 10⁸ of the dark-matter density. The setup's survival rule alone allows much more. A population at 10¹⁶ g is permitted by that rule and already breaks the bound, and in principle the loss can reach a fraction of 1/3.

The integrand comes from the lifetime law. With τ(M) ∝ M³, a hole loses mass at the rate dM/dt = −M/(3τ(M)). So each hole sheds the fraction 1/(3τ) of its mass per second. Weighting by mass density gives the mass density radiated per second, ∫ dρ_PBH(M)/(3τ(M)). Multiplying by t_U gives the loss over one cosmic age:

  ∫ t_U / (3 τ(M)) dρ_PBH(M) ≤ ρ_DM / 10⁸.

## How it follows from the hypothesis
1. **The window holds all the PBH mass.** The hypothesis says ρ_PBH(Icc) = ρ_DM, and the setup says ρ_PBH(univ) ≤ ρ_DM. Write ρ_PBH(univ) = ρ_PBH(Icc) + ρ_PBH(Iccᶜ). Since ρ_PBH(Icc) is finite, ρ_PBH(Iccᶜ) = 0. So almost every hole (weighted by mass) has M ∈ [10¹⁷, 10²³] g.
2. **Lifetime grows with mass** (`lifetime_mono`): for 0 < m ≤ M, m³ ≤ M³, so τ(m) ≤ τ(M).
3. **Numerical bound at the lower edge** (`lifetime17`): using π ≥ 3, 3τ(10¹⁷ g) ≥ 10⁸ t_U. The actual value is τ ≈ 8×10²⁵ s, against t_U = 4.35×10¹⁷ s.
4. **Pointwise rate bound** (`rate_le`): for M ≥ 10¹⁷ g, steps 2 and 3 give t_U/(3τ(M)) ≤ t_U/(3τ(10¹⁷)) ≤ 10⁻⁸.
5. **Integrate.** By step 1 the bound holds almost everywhere. So the integral is at most 10⁻⁸ · ρ_PBH(univ), which is at most 10⁻⁸ ρ_DM.

## Why the hypothesis is needed
The survival rule only removes holes with τ < t_U, so on its own it still allows a loss fraction up to 1/3. Take `lightWorld`, with all dark matter in holes of 10¹⁶ g. Their lifetime is about 8×10²² s, which is at least t_U, so the world is valid. Using π ≤ 4, 3τ(10¹⁶) ≤ 10⁸ t_U/2. The loss over one age is then t_U/(3τ) ≥ 2×10⁻⁸ > 10⁻⁸, so the Result fails.

The bound comes from the hypothesis pushing every hole above 10¹⁷ g, together with the Hawking lifetime law. It bounds an integral of the evaporation rate over the whole mass distribution. That needs the window to hold all of the mass, not just most of it.

```lean
open MeasureTheory

/-- Fraction of the cosmological dark-matter density radiated away by Hawking
emission over one present age of the universe. A hole of lifetime `τ ∝ M^3` loses
mass at rate `M / (3 τ)`, so the radiated mass density per second is
`∫ 1 / (3 τ(M)) dρ_PBH(M)`. Result: this depletion is below one part in 10^8. -/
def Result (w : World) : Prop :=
  ∫⁻ M, ENNReal.ofReal (tUniverse / (3 * lifetime M)) ∂w.pbh
    ≤ ENNReal.ofReal (w.ρDM / 10 ^ 8)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Result is an inequality that allows equality (≤ 10⁻⁸ ρ_DM). The English headline says "less than 10⁻⁸", which is stricter. The English also says the radiation "removes" mass. The formula actually multiplies today's emission rate by t_U, which is a linearised estimate, not the mass actually lost. The prose then makes extra claims that are not part of the Result: that `lightWorld` at 10¹⁶ g breaks the bound, and that the loss "can reach 1/3". Those may be proved elsewhere, but they go beyond Result. Small mismatches, but under hostile review that is a NO.
- **FROM_WILD:** The proof only uses the hypothesis to say that no PBH mass lies below 10¹⁷ g. Everything else is the τ ∝ M³ lifetime law and one number: τ(10¹⁷ g) ≈ 8×10²⁵ s ≫ 10⁸ t_U. The wild part, that PBHs make up *all* the dark matter, plays no role. Any PBH population above 10¹⁷ g, whatever fraction of the dark matter it is, satisfies the bound in the form ≤ 10⁻⁸ ρ_PBH. Saying "pbh(Icc) = ρDM" is just a mass cutoff in disguise, and the result is ordinary Hawking-lifetime arithmetic. The hypothesis is decorative.
- **NOVELTY:** Textbook material. Holes heavier than about 5×10¹⁴ g survive to today, and for M ≳ 10¹⁷ g evaporation is described as negligible, with mass staying nearly constant. That is exactly why the asteroid-mass window has a lower edge set by evaporation constraints. Search: "primordial black hole 10^17 g Hawking evaporation lifetime ... negligible". The 1/(3τ) mass-loss form follows directly from dM/dt ∝ −M⁻².
- **Verdict:** Not worth keeping. It is a reworded lower mass cutoff plus a known order-of-magnitude fact.

Sources:
- [Primordial black holes: formation, spin and type II (arXiv:2409.01934)](https://arxiv.org/pdf/2409.01934)
- [Lecture notes on inflation and primordial black holes (arXiv:2112.05716)](https://arxiv.org/pdf/2112.05716)
- [New cosmological constraints on primordial black holes (arXiv:0912.5297)](https://arxiv.org/pdf/0912.5297)
