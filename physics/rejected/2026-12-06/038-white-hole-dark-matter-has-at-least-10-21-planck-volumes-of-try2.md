# White-hole dark matter has at least 10^21 Planck volumes of hidden interior per Planck mass of dark matter

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-has-at-least-10-21-planck-volumes-of-try2.lean](038-white-hole-dark-matter-has-at-least-10-21-planck-volumes-of-try2.lean)

## Result
Let V_evap be the total interior volume of the end-state objects of all evaporated species, per unit of ordinary space. This is the sum of n_i · V_i over the evaporated species i. Then

  m_P · V_evap ≥ 10^21 · l_P^3 · ρ_DM.

So for each Planck mass of observed dark matter, the remnants of evaporated holes hold at least 10^21 Planck volumes of interior space. From outside, each of these objects has only Planck mass. The bound fixes the scale of hidden interior volume set by the total dark-matter density. It does not depend on how many species there are, their densities or their formation masses.

## How it follows from the hypothesis
1. Take an evaporated species i < n. The hypothesis says it became a white hole that still exists, so its term in ρ_rem is exactly n_i · M_i. A species that has not evaporated contributes 0 to ρ_rem and 0 to V_evap.
2. Primordial holes are macroscopic (m0 ≥ 10^6 m_P), so m0/m_P ≥ 10^6 and (m0/m_P)^4 ≥ 10^24. The huge-interior clause then gives V_i ≥ (m0/m_P)^4 l_P^3 ≥ 10^24 l_P^3.
3. The Planck-scale mass clause gives M_i ≤ 10 m_P. So 10^23 l_P^3 M_i ≤ 10^24 l_P^3 m_P ≤ m_P V_i. This is where the large volume and the small mass combine.
4. Multiply by n_i ≥ 0 to get the same bound term by term: 10^23 l_P^3 (n_i M_i) ≤ m_P (n_i V_i). Summing over species gives 10^23 l_P^3 ρ_rem ≤ m_P V_evap.
5. The remnants are at least 1% of the dark matter (ρ_rem ≥ ρ_DM/100). So 10^21 l_P^3 ρ_DM ≤ 10^23 l_P^3 ρ_rem ≤ m_P V_evap.

## Why the hypothesis is needed
The bound depends on three parts of the wild claim together:
- evaporation ends in an object with a huge interior (V ≥ (m0/m_P)^4 l_P^3);
- that object has Planck mass;
- such objects make up a non-negligible share of the dark matter.

Two other kinds of remnant would not give the bound:
- An ordinary Planck-mass remnant with Planck-size interior gives an interior volume about 10^24 times too small.
- Without remnants there is no hidden volume at all.

In the world `wNo`, the 10^6 m_P holes have evaporated and left nothing. There V_evap = 0, while 10^21 l_P^3 ρ_DM > 0, so the Result fails.

```lean
open Classical in
/-- Total present interior volume, per unit ordinary volume, of the end-state
objects of all species that have finished evaporating. -/
def evapVol (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i * w.remVol i else 0

/-- Evaporated-hole end states hide at least 10^21 Planck volumes of interior
per Planck mass of observed dark matter. -/
def Result (w : World) : Prop :=
  10 ^ 21 * w.lP ^ 3 * w.rhoDM ≤ w.mP * evapVol w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches what Result says, and the derivation sketch is the right one. Read as a consequence of Hypothesis, Result states m_P·V_evap ≥ 10^21 l_P^3 ρ_DM. V_evap sums n_i·V_i over evaporated species, and under the hypothesis those are exactly the white-hole remnants. The English does not overclaim.
- **FROM_WILD:** The proof uses the hypothesis, but only by multiplying together numbers that the hypothesis itself states:
  - Each remnant has interior volume V ≥ (m0/m_P)^4 l_P^3, and the 10^6 m_P "macroscopic" assumption makes that at least 10^24 l_P^3.
  - Each remnant has mass M ≤ 10 m_P.
  - Remnants are at least 1% of the dark matter.
  
  Combining these gives 10^24 / 10 / 100 = 10^21. That figure comes only from three cutoffs the formaliser chose (10^6, 10, 1%); no physics produces it. The physical content reduces to "dark matter made of Planck-mass objects with huge interiors contains a lot of interior volume per unit mass," which just restates the hypothesis's "huge interior" and "makes up dark matter" clauses. The counterexample `wNo` only shows that dropping the hypothesis removes the volume, which is trivial. The hypothesis is used here as a set of numbers to multiply, not as a real physical premise. A referee should reject this as a restatement.
- **NOVELTY:** The idea is already in the source literature, even though nobody prints the number 10^21. Vidotto and Rovelli describe the remnants as "small-mass white holes with large interiors" whose tunnelling time is of order m^4. They use this to argue that information is stored in the interior. Scaling that per unit of dark-matter mass is routine, and the specific constant depends on the formaliser's cutoffs, so it has no physical meaning. I ran one web search (white-hole remnants, interior volume, Planck volumes); it found these papers but not this exact bound.

Sources:
- [Rovelli & Vidotto, arXiv:1805.03872](https://arxiv.org/abs/1805.03872v2)
- [Vidotto & Rovelli, "White-hole dark matter and the origin of past low-entropy", arXiv:1804.04147](https://arxiv.org/abs/1804.04147v3) ([ar5iv](https://ar5iv.labs.arxiv.org/html/1804.04147))
- [Barrau, "Closer look at white hole remnants", arXiv:2101.01949](https://arxiv.org/pdf/2101.01949)
- [Rovelli, CERN talk slides](https://indico.cern.ch/event/1203470/contributions/5904977/attachments/2858750/5001067/Carlo.pdf)
