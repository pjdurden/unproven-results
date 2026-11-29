# White-hole dark matter is mostly hidden interior space, with a mean interior density at most 10^-23 of the Planck density

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-is-mostly-hidden-interior-space-with-try2.lean](038-white-hole-dark-matter-is-mostly-hidden-interior-space-with-try2.lean)

## Result
Suppose the white-hole remnant hypothesis holds. Count only the dark remnants: the white holes that came from evaporated holes, still exist today and have zero non-gravitational cross-section. Add up their interior volume per unit of ordinary cosmic volume and call it V_hid. Then:

1. **Interior density.** The present remnant mass density ρ_rem is at most 10^-23 (m_P / l_P^3) · V_hid. So the remnants' mass spread over their own interiors has a mean density at most 10^-23 of the Planck density. These are not dense Planck-scale relics. They are very dilute pockets of interior space.
2. **Total hidden volume.** V_hid ≥ 10^21 (l_P^3 / m_P) · ρ_DM. The observed dark-matter density alone sets a lower bound on how much interior volume is hidden inside the universe.

Neither statement holds for an ordinary Planck-mass relic of Planck size. Both fail when evaporation leaves nothing behind.

## How it follows from the hypothesis
1. **Each species starts far above the Planck mass.** Write x_i = m0_i / m_P. The `macroscopic` assumption gives x_i ≥ 10^6, so x_i^4 ≥ 10^24.
2. **Each remnant has a huge interior.** For an evaporated species, the hypothesis gives remVol_i ≥ x_i^4 l_P^3. With step 1, remVol_i ≥ 10^24 l_P^3.
3. **Each remnant is light.** The hypothesis gives remMass_i ≤ 10 m_P. With step 2: 10^23 l_P^3 · remMass_i ≤ 10^24 m_P l_P^3 ≤ m_P · remVol_i. Multiplying by the nonnegative number density n_i gives the same inequality for mass density against interior-volume density, species by species.
4. **Every counted remnant is dark.** For each species that counts toward ρ_rem (evaporated, a white hole, still alive), the hypothesis also gives remCross_i = 0. So that species also counts toward V_hid. A species that does not count toward ρ_rem contributes 0 to both sides.
5. **Summing over species.** Adding up step 3 over all species gives 10^23 l_P^3 ρ_rem ≤ m_P V_hid. This is part 1 of the Result.
6. **Using the dark-matter fraction.** The hypothesis gives ρ_DM / 100 ≤ ρ_rem. Then 10^21 l_P^3 ρ_DM = 10^23 l_P^3 (ρ_DM/100) ≤ 10^23 l_P^3 ρ_rem ≤ m_P V_hid. This is part 2.

## Why the hypothesis is needed
Without the hypothesis, the end-state objects have no lower bound on volume, no upper bound on mass and no darkness condition. Step 3 needs all three: the Rovelli–Vidotto interior volume, the Planck-scale remnant mass, and step 4's zero cross-section. Part 2 also needs the remnants to be a real share of the dark matter.

In the world `wNo`, the same 10^6-Planck-mass holes evaporate but leave no remnant. There, V_hid = 0, while 10^21 l_P^3 ρ_DM = 10^21 > 0, so the Result fails.

An ordinary Planck-mass relic with interior volume of about l_P^3 would also break part 1, so the bound comes from the white-hole interior and not just from mass counting.

```lean
open Classical in
/-- Total interior volume, per unit ordinary volume, of the dark white-hole
remnants: those formed from evaporated holes, still alive today, and with
zero non-gravitational cross-section. -/
def World.hiddenVol (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i ∧ w.remCross i = 0
    then w.numDens i * w.remVol i else 0

/-- The remnant mass density is at most 10^-23 Planck densities times the
hidden interior volume density, and the hidden interior volume density is at
least 10^21 l_P^3 rho_DM / m_P. -/
def Result (w : World) : Prop :=
  10 ^ 23 * w.lP ^ 3 * w.rhoRem ≤ w.mP * w.hiddenVol ∧
  10 ^ 21 * w.lP ^ 3 * w.rhoDM ≤ w.mP * w.hiddenVol
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On MATCH.** The two inequalities in the English summary match Result: part 1 says mean interior density is at most 10^-23 m_P/l_P^3, and part 2 says V_hid ≥ 10^21 l_P^3 ρ_DM / m_P. But the English also claims things that Result does not state, and one of them is false:
- It says "Both fail when evaporation leaves nothing behind." In `wNo`, ρ_rem = 0 and V_hid = 0, so part 1 becomes 0 ≤ 0 and holds. Only part 2 fails there.
- It says "Neither statement holds for an ordinary Planck-mass relic of Planck size." This is a counterfactual comparison. Result does not formalize it and nothing proves it.
- The headline "mostly hidden interior space" and "very dilute pockets" are interpretation added on top of the inequalities.

**On FROM_WILD.** Result is arithmetic on numbers that were put into the hypothesis by hand.
- The hypothesis stipulates remVol ≥ (m0/m_P)^4 l_P^3. The modelling assumption `macroscopic` gives m0/m_P ≥ 10^6, so remVol ≥ 10^24 l_P^3.
- The hypothesis also stipulates remMass ≤ 10 m_P. Dividing gives a density of at most 10^-23 of the Planck density, which is part 1.
- Part 2 multiplies part 1 by the stipulated 1% dark-matter fraction.
- The zero cross-section condition is decorative. It only re-filters the same sum: every counted remnant already has remCross = 0 by assumption.
- The physical content ("Planck mass, huge interior") is written in as an axiom and then restated as a ratio. Nothing about tunnelling, white holes or dark matter does any work beyond these inequalities. The 10^-23 figure also depends on the arbitrary cutoff of 10^6 m_P in `macroscopic`, and on choosing m^4 for the volume. Christodoulou–Rovelli-type estimates of interior volume scale differently (closer to m^5 at the end of evaporation), so the exponent is a modelling choice too.

**On NOVELTY.** "A Planck-mass remnant with an enormous interior volume" is the central point of the Rovelli–Vidotto proposal, so "low mean interior density" just restates it. I ran one web search. It found the core proposal and white-hole lifetime of order m_o^4, but no source that states the m^4 interior-volume scaling. I'm relying on my own knowledge of the literature for that.

**Verdict:** not worth keeping. Result restates assumptions as a ratio, and the English overclaims and includes a false claim about `wNo`.

Sources:
- [arXiv:1805.03872 (Rovelli–Vidotto, Small black/white hole stability and dark matter)](https://arxiv.org/abs/1805.03872v2)
- [arXiv:1804.04147 (White-hole dark matter and the origin of past low-entropy)](https://arxiv.org/abs/1804.04147v3)
- [arXiv:2407.09584 (Planck stars, White Holes, Remnants review)](https://arxiv.org/pdf/2407.09584)
- [arXiv:2101.01949 (Closer look at white hole remnants)](https://ar5iv.labs.arxiv.org/html/2101.01949)
