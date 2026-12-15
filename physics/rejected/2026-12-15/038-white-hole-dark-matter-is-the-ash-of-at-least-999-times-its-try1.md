# White-hole dark matter is the ash of at least 999 times its own mass, with a ratio capped by cosmic age and paid for in interior volume

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-is-the-ash-of-at-least-999-times-its-try1.lean](038-white-hole-dark-matter-is-the-ash-of-at-least-999-times-its-try1.lean)

## Result

Let R be the mass radiated by all evaporated primordial holes, per unit volume of today's universe, divided by the observed dark-matter density. Radiated mass is counted as initial mass minus remnant mass, at emission, with no redshift loss. If white-hole remnants supply some or all of the dark matter, then all of the following hold.

1. **Floor:** R ≥ 999. The holes threw away at least 999 times the mass of all the dark matter seen today.
2. **Ceiling from the cosmic clock:** 5120 π t_P R³ ≤ t_universe. For the real universe (age about 8 × 10^60 Planck times) this gives R below roughly 8 × 10^18, whatever the mass spectrum of the holes.
3. **Hidden volume:** the total remnant interior volume per unit volume of space is at least (ρ_DM / m_P) · l_P³ · R⁴. The interior space hidden inside dark matter grows at least as the fourth power of the radiated mass.

The three bounds hold for any number of species and any mixture of initial masses and abundances. They tie together a quantity that was radiated away (R), a clock reading (the age of the universe) and a quantity hidden from outside observers (interior volume). No individual hole mass or number density appears in them.

## How it follows from the hypothesis

Write x = m0/m_P for a species, μ for its remnant mass, and ρ_rem for the remnant density.

1. (`weights`) By the hypothesis every evaporated species is a white hole that survives today. So ρ_rem, the radiated mass and the interior volume are sums over the same species with the same nonnegative weights a_i.
2. (`hle`, `hge`) The dark-matter budget gives ρ_DM/100 ≤ ρ_rem ≤ ρ_DM.
3. (`hA`, `hR`) Each remnant has μ ≤ 10 m_P while m0 ≥ 10^6 m_P, so m0 − μ ≥ 99999 μ. Summing gives radiated mass ≥ 99999 ρ_rem ≥ 999 ρ_DM, which is the floor.
4. (`tangent3`, `tangent4`) For x, r ≥ 0, the tangent-line inequalities x³ ≥ 3r²x − 2r³ and x⁴ ≥ 4r³x − 3r⁴ hold, because the differences factor as (x − r)² times a nonnegative polynomial.
5. (`termB`, `hB`) Having evaporated by today means 5120 π t_P x³ < t_universe. Combine this with the cubic tangent line and m_P ≤ μ, then sum over species. For every r ≥ 0, 5120 π t_P (3r² · radiated − 2r³ ρ_rem) ≤ t_universe · ρ_rem.
6. (`finalB`) Choose r = R, the population-wide ratio. Since radiated = R ρ_DM and ρ_rem ≤ ρ_DM, the left side is at least 5120 π t_P R³ ρ_DM and the right side is at most t_universe ρ_DM. Cancelling ρ_DM gives the ceiling.
7. (`termC`, `hC`, `finalC`) Repeat with the quartic tangent line and the interior volume law, volume ≥ x⁴ l_P³. Setting r = R gives l_P³ R⁴ ρ_DM ≤ m_P · (interior volume density), which is the third bound.

Steps 4 to 7 amount to a convexity argument over the whole population. The ratio R is a single collective number, yet it obeys the same cubic and quartic laws as an individual hole.

## Why the hypothesis is needed

The Lean theorem `needs` uses the world `wNo`, where the same holes evaporate and leave nothing. If the Result held there, R would be at least 999, so the third bound would demand a positive interior volume. The actual interior volume is zero, a contradiction.

The other two bounds also depend on the hypothesis, as a direct calculation shows:

- **Floor:** with no primordial holes at all, R = 0 and the floor fails.
- **Ceiling:** take `wNo` with its number density raised to 1000. Then R = 10^9, and 5120 π · 10^27 far exceeds the age 10^23, so the ceiling fails. Without remnants, nothing ties the number of evaporated holes to the dark-matter density.

The specific inputs used are the Planck-scale remnant mass (both sides), survival until today, the interior volume law, and the remnant share of the dark matter (both sides).

```lean
open Classical in
/-- Mass radiated away by all holes that have finished evaporating,
per unit volume of the present universe (initial mass minus final mass,
counted at emission, with no redshift loss). -/
def World.radiated (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * (w.m0 i - w.remMass i) else 0

open Classical in
/-- Total interior volume of the end-state objects of evaporated holes,
per unit volume of the present universe. -/
def World.interior (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * w.remVol i else 0

/-- Radiated mass density in units of the observed dark-matter density. -/
def World.burnRatio (w : World) : ℝ := w.radiated / w.rhoDM

/-- The burn ratio is at least 999, its cube is capped by the age of the
universe, and its fourth power bounds the hidden interior volume below. -/
def Result (w : World) : Prop :=
  999 ≤ w.burnRatio ∧
  5120 * Real.pi * w.tP * w.burnRatio ^ 3 ≤ w.tUniv ∧
  (w.rhoDM / w.mP) * w.lP ^ 3 * w.burnRatio ^ 4 ≤ w.interior
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH**
- The three English bounds are the three Lean conjuncts: 999 ≤ R, 5120π t_P R³ ≤ t_univ, and (ρ_DM/m_P) l_P³ R⁴ ≤ interior.
- The definition of R is stated honestly: initial minus final mass, at emission, no redshift, per present volume.
- The numerical ceiling is right: (8×10^60 / 16085)^(1/3) ≈ 7.9×10^18.
- Two things are under-disclosed in the headline:
  - "Some or all" dark matter means at least 1%. This appears only in step 2 of the derivation.
  - The floor needs m0 ≥ 10^6 m_P. This appears only in step 3.
- "Grows at least as the fourth power" describes a lower bound, not a dynamical law.

**FROM_WILD**

The Lean result does need the hypothesis as a whole: `wNo` fails it. But the wild content, tunnelling into long-lived white holes with huge interiors, does no real work.

1. **Floor (R ≥ 999).** This comes from two hand-set numbers.
   - The modelling field `macroscopic` (m0 ≥ 10^6 m_P) and μ ≤ 10 m_P give a ratio of at least 99999. Multiplying by the arbitrary 1% share gives about 999.99.
   - Changing either cutoff changes the "prediction", so 999 is not a physical number.
   - It says only that a heavy object leaving a light relic radiated most of its mass.
2. **Ceiling.** For one species supplying all the dark matter with μ = m_P, R = m0/m_P − 1. The bound is then essentially "the hole has evaporated by now", t_evap < t_univ.
   - That is the standard Hawking-time cutoff. It already appears as m_o³ < T_H, Eq. (5) of the source paper.
   - It uses only a minimum relic mass and the dark-matter budget. Any stable Planck-mass relic gives the same bound, with no white hole, tunnelling or interior needed.
3. **Interior volume.** This is the only conjunct that touches the distinctive white-hole content, and it restates an assumption.
   - The hypothesis assumes volume ≥ (m0/m_P)⁴ l_P³ for each hole. The result is that same law averaged over the population.
   - The exponent 4 is put in by hand and comes back out.
4. **Extension to mixtures.** The tangent-line step is the power-mean (Jensen) inequality for x³ and x⁴. That is known mathematics, not a consequence of white holes.
5. **Unused clauses.** Zero cross-section and the t_P(m0/m_P)⁴ lifetime law play no part in the derivation. The `whiteHole` label and survival until today only ensure that the holes are counted in ρ_rem.

**Physics objection**
- R compares energy at emission with today's density and ignores redshift. It is therefore not a present-day radiation density, and it cannot be compared directly with a background-radiation or nucleosynthesis limit.
- The interior volume is hidden from outside observers, so the third bound gives no test.

**NOVELTY**

I ran three web searches, covering white-hole remnant dark matter and radiated mass, Planck relics and emitted energy, and interior-volume bounds with Jensen's inequality. I then checked the two closest papers through tool-extracted summaries of their HTML versions, not a full reading. I did not find the population bounds in R, R³ and R⁴. The ingredients are known:
- https://arxiv.org/abs/1805.03872 (source paper): lifetime ~ m_o⁴, evaporation condition m_o³ < T_H, and the resulting initial-mass window. The extraction found no comparison of radiated energy with remnant density.
- https://arxiv.org/abs/2101.01949 ("Closer look at white hole remnants"): the same M³ and M⁴ conditions, plus relic density against initial mass and abundance, including inflation and the mass spectrum. These constraints are more physical than the ones here.
- https://arxiv.org/abs/1804.04147 (white-hole dark matter and past low entropy): related proposal, seen in search results only.
- https://www.nature.com/articles/329308a0.pdf (appears to be MacGibbon 1987): Planck-mass relics of evaporating holes as dark matter, without white holes. Seen in search results only.

NOT FOUND means only that this packaging did not turn up. It is a short corollary of known ingredients.

**VERDICT: not worth keeping.** It averages the assumed x³ and x⁴ laws over a population, and adds a floor set by arbitrary cutoffs.
