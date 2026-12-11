# White-hole dark matter hides at least 10^21 Planck volumes of interior space per Planck mass of dark matter

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-hides-at-least-10-21-planck-volumes-o-try3.lean](038-white-hole-dark-matter-hides-at-least-10-21-planck-volumes-o-try3.lean)

## Result
In any world where the hypothesis holds, count the interior volume of every surviving white-hole remnant, weighted by its present number density. Call this the hidden-volume density V_hid. The observed dark-matter density then satisfies

  10^21 · l_P^3 · ρ_DM ≤ m_P · V_hid.

In words: each Planck mass of observed dark matter comes with at least 10^21 Planck volumes of interior space that cannot be seen from outside. Put the other way, the dark matter's mass per unit of hidden interior volume is at most 10^-21 of the Planck density. This bound is fixed, and it holds whatever the progenitor masses, abundances or the age of the universe.

## How it follows from the hypothesis
1. Being macroscopic means m0 ≥ 10^6 m_P, so m0/m_P ≥ 10^6 and (m0/m_P)^4 ≥ 10^24 (`ratio_ge`).
2. Take any species that counts toward ρ_rem (it has evaporated, became a white hole and survives today). The hypothesis says its interior volume satisfies V ≥ (m0/m_P)^4 l_P^3. By step 1, V ≥ 10^24 l_P^3.
3. The hypothesis also caps its mass at M ≤ 10 m_P. So 10^23 l_P^3 · M ≤ 10^24 l_P^3 · m_P ≤ m_P · V. Multiplying by the non-negative number density gives the same inequality term by term (`term_le`, inside `sum_bound`).
4. Species that do not count contribute 0 to both sums. Summing gives 10^23 l_P^3 ρ_rem ≤ m_P V_hid (`sum_bound`).
5. The hypothesis says remnants make up at least 1% of the dark matter: ρ_DM/100 ≤ ρ_rem. Combining with step 4 gives 10^21 l_P^3 ρ_DM ≤ m_P V_hid (`main`).

## Why the hypothesis is needed
Three parts of the hypothesis carry the bound together:
- The Rovelli–Vidotto interior volume, which grows like (m0/m_P)^4. This is the wild "huge interior" claim.
- The Planck-scale mass of the remnant.
- The claim that these objects are a real share of the dark matter.

If evaporated holes leave nothing behind (the world `wNo`), no species counts, so V_hid = 0. The bound would then need 10^21 ≤ 0, which is false. A stable Planck relic with an ordinary Planck-size interior would also fail the bound by about 21 orders of magnitude. So the result really depends on the white-hole interior geometry, not just on the remnant's mass.

```lean
open Classical in
/-- Present density of hidden interior volume: interior volume of surviving
white-hole remnants, weighted by their number density. -/
def World.hiddenVol (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

/-- Every Planck mass of observed dark matter is accompanied by at least
10^21 Planck volumes of hidden interior space. -/
def Result (w : World) : Prop :=
  10 ^ 21 * w.lP ^ 3 * w.rhoDM ≤ w.mP * w.hiddenVol
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **Match.** The English says what `Result` says: 10^21 · l_P^3 · ρ_DM ≤ m_P · V_hid. Here V_hid counts only surviving white-hole remnants, and the English says so. The rephrasing "mass per hidden volume ≤ 10^-21 of the Planck density" is the same inequality rearranged, which is fine because V_hid > 0 under the hypothesis. "Whatever the progenitor masses" is also fine, because the macroscopic floor of 10^6 m_P is built into `World`. The English claims nothing beyond the formula.
- **From the wild part.** No. The result is just three clauses of `Hypothesis` multiplied together, plus one modelling assumption:
  - V ≥ (m0/m_P)^4 · l_P^3
  - M ≤ 10 · m_P
  - ρ_rem ≥ ρ_DM / 100
  - m0 ≥ 10^6 · m_P (the modelling assumption)

  That gives a volume-to-mass ratio of at least 10^24 / 10 = 10^23, and the 1% share turns it into 10^21. The hypothesis was written to say "Planck-mass objects with interiors of at least 10^24 Planck volumes are ≥1% of the dark matter." The result divides those numbers and says "a lot of hidden volume per unit of dark-matter mass." Nothing new comes out.
  - The constant 10^21 is not physics. It comes entirely from three arbitrary choices in the formalisation: the 10^6 floor in `macroscopic`, the factor 10 in the mass cap, and the 1% threshold.
  - The "why needed" argument doesn't help. It shows only that the conclusion fails when the assumed clauses are removed (`wNo`, or a remnant with a Planck-size interior). That is expected when the conclusion restates those clauses.
  - So the wild clause is used, but only by trivial instantiation. This is a restatement plus arithmetic, not a consequence.
- **Novelty.** No paper states this exact inequality, but the content is already in the source literature:
  - Rovelli–Vidotto describe Planck-mass white holes with very large interiors, lifetimes scaling as m_o^4, and a dark-matter role. They estimate roughly one Planck-scale white hole per 10,000 km³ at local dark-matter density.
  - I recall, but did not re-verify in this session, that the m_0^4 interior-volume scaling at the end of evaporation comes from the Christodoulou–De Lorenzo / Rovelli work on volumes inside old black holes.

  Search: "Rovelli Vidotto white hole remnants dark matter interior volume m^4 Planck volume". I found no source with the specific 10^21 number. That is unsurprising, since the number is an artefact of the formalisation.
- **Verdict: not worth keeping.** It is a decorative restatement of the hypothesis with arbitrary numbers. It is not a derived physical consequence.

Sources:
- [arXiv:1805.03872 – Small black/white hole stability and dark matter](https://arxiv.org/abs/1805.03872v2)
- [arXiv:1804.04147 – White-hole dark matter and the origin of past low-entropy](https://arxiv.org/abs/1804.04147v3)
- [ar5iv version of 1804.04147](https://ar5iv.labs.arxiv.org/html/1804.04147)
- [arXiv:1805.03224 – Pre-big-bang black-hole remnants and past low entropy](https://arxiv.org/abs/1805.03224v2)
- [Rovelli talk slides, CERN Indico](https://indico.cern.ch/event/1203470/contributions/5904977/attachments/2858750/5001067/Carlo.pdf)
