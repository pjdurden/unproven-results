# White-hole dark matter holds at least 10^21 Planck volumes of hidden interior per Planck mass of dark matter

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-holds-at-least-10-21-planck-volumes-o-try2.lean](038-white-hole-dark-matter-holds-at-least-10-21-planck-volumes-o-try2.lean)

## Result
Take any world where the hypothesis holds. Add up the interior volumes of all the white-hole remnants that exist today, per unit of ordinary cosmic volume. Call this the interior-volume density V_int. Then

  m_P · V_int ≥ 10^21 · l_P^3 · ρ_DM.

So every Planck mass of observed dark matter comes with at least 10^21 Planck volumes of interior space that does not show up in the exterior geometry. The bound does not depend on the remnant number densities or the initial masses. It also does not depend on what fraction of dark matter the remnants make up, as long as that fraction is at least 1%.

## How it follows from the hypothesis
1. **Each primordial hole is large compared with the Planck mass.** The `macroscopic` assumption gives m0_i ≥ 10^6 m_P. So m0_i/m_P ≥ 10^6 and (m0_i/m_P)^4 ≥ 10^24.
2. **Each surviving remnant has a big interior.** If species i has evaporated, the hypothesis gives remVol_i ≥ (m0_i/m_P)^4 l_P^3. With step 1, remVol_i ≥ 10^24 l_P^3.
3. **Each remnant is light.** The hypothesis caps the remnant mass at remMass_i ≤ 10 m_P.
4. **Compare the terms one species at a time.** For every species counted in ρ_Rem, steps 2 and 3 together with n_i ≥ 0 give
   10^23 l_P^3 · n_i · remMass_i ≤ 10^23 l_P^3 · n_i · 10 m_P = m_P · n_i · 10^24 l_P^3 ≤ m_P · n_i · remVol_i.
   Species that are not counted contribute 0 to both sides.
5. **Sum over species.** Summing step 4 gives 10^23 l_P^3 · ρ_Rem ≤ m_P · V_int.
6. **Use the dark-matter fraction.** The hypothesis gives ρ_Rem ≥ ρ_DM/100. So 10^21 l_P^3 ρ_DM = 10^23 l_P^3 (ρ_DM/100) ≤ 10^23 l_P^3 ρ_Rem ≤ m_P V_int.

## Why the hypothesis is needed
The inequality fails whenever the evaporated holes do not leave remnants with huge interiors. In `wNo` the same population evaporates but leaves nothing (fate = noRemnant). Then V_int = 0 while ρ_DM = 1, and the claim would read 10^21 ≤ 0.

A generic Planck-mass relic, such as a stable Hawking remnant, has a Planck-size interior. That would also violate the bound by a factor of about 10^21. What makes the bound true is the specific Rovelli–Vidotto claim that the interior volume scales as (m0/m_P)^4. The mass cap only converts mass density into a count of objects. The fraction of at least 1% only ties that count to the observed ρ_DM.

```lean
open Classical in
/-- Total interior volume, per unit cosmic volume, of the white-hole remnants
that formed from evaporated holes and still exist today. -/
def World.remInterior (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

def Result (w : World) : Prop :=
  10 ^ 21 * w.lP ^ 3 * w.rhoDM ≤ w.mP * w.remInterior
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH.** The English headline says there are at least 10^21 Planck volumes of interior per Planck mass of dark matter. In symbols that is m_P·V_int ≥ 10^21·l_P^3·ρ_DM, which is exactly what `Result` says. A few extra phrases are commentary, not added claims: "does not show up in the exterior geometry", and "independent of number densities and initial masses". They don't make the claim stronger, so this is a YES.

**2. FROM_WILD.** The answer is NO. The result is a restatement of the hypothesis followed by arithmetic.
- The volume bound remVol ≥ (m0/m_P)^4·l_P^3 is written into `Hypothesis` as a postulate. Its docstring already spells out "≥ 10^24 l_P^3", taking the 10^6 factor from the `macroscopic` modelling assumption.
- The mass cap remMass ≤ 10 m_P and the "≥ 1% of ρ_DM" condition are numbers the formaliser picked.
- The result is just volume divided by mass, scaled by the fraction: 10^24 / 10 / 100 = 10^21. No physics happens between hypothesis and result. The three hand-chosen constants are divided into each other.
- The truly wild parts carry no weight here. Those are black-to-white-hole tunnelling, the lifetime τ ~ m0^4, and stability. Only the postulated volume inequality is used.
- Even the m^4 volume scaling is not derived. It is imposed. In the literature, the interior volume at the end of evaporation comes from the Christodoulou–Rovelli maximal-volume construction. That construction gives a bound of order m0^4 or higher, depending on the convention, and m0^4 is the figure Rovelli–Vidotto use. So the formalisation fixed the exponent by hand.
- Change any of the constants 10^6, 10, or 1% and the 10^21 changes with them. That shows the result is decorative bookkeeping, not a consequence of the hypothesis.
- The "why the hypothesis is needed" counterexample (`wNo`) only shows that removing the postulate removes the conclusion. That is trivially true of any restatement.

**3. NOVELTY.** The idea is already in the source papers. Rovelli–Vidotto explicitly describe Planck-mass white-hole remnants with huge interiors as dark matter and estimate their number density: about one per 10,000 km³ at the local dark-matter density. Turning that into a "volume per unit dark-matter mass" figure is a one-line rewrite of their own picture. I found no separate paper that states this exact 10^21 ratio, but it isn't a new result. One search was run: "Rovelli Vidotto white hole remnants dark matter interior volume m^4 Planck".

Verdict: not worth keeping. The result is a correct inequality, but it is a ratio of the formaliser's own constants and doesn't test anything specific to the hypothesis.

Sources:
- [arXiv:1805.03872](https://arxiv.org/abs/1805.03872v2)
- [arXiv:1804.04147, White-hole dark matter and the origin of past low-entropy](https://arxiv.org/abs/1804.04147v3)
- [ar5iv HTML of 1804.04147](https://ar5iv.labs.arxiv.org/html/1804.04147)
- [arXiv:1805.03224](https://arxiv.org/abs/1805.03224v2)
- [Rovelli CERN talk slides](https://indico.cern.ch/event/1203470/contributions/5904977/attachments/2858750/5001067/Carlo.pdf)
