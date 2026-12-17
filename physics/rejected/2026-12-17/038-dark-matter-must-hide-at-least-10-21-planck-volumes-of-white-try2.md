# Dark matter must hide at least 10^21 Planck volumes of white-hole interior per Planck mass

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [038-dark-matter-must-hide-at-least-10-21-planck-volumes-of-white-try2.lean](038-dark-matter-must-hide-at-least-10-21-planck-volumes-of-white-try2.lean)

## Result

Under the hypothesis, add up the interior volume of every white-hole remnant that exists today, weighted by its number density. This total is at least 10^21 l_P^3 ρ_DM / m_P. Put another way, each Planck mass of observed dark matter has, on average, at least 10^21 Planck volumes of interior space hidden behind it. The remnants are dark in the ordinary sense, and almost all of their geometry is also hidden from the outside. The bound involves only the observed dark-matter density and Planck units. It does not depend on the unknown initial mass spectrum, the abundances or the number of species.

## How it follows from the hypothesis

1. Every primordial hole starts with m0 ≥ 10^6 m_P (the modelling assumption). So (m0/m_P)^4 ≥ 10^24 (lemma `m0ratio`).
2. Take any species that counts toward ρ_Rem, meaning it has evaporated, became a white hole and still exists today. The "huge interior" clause gives V ≥ (m0/m_P)^4 l_P^3. By step 1, V ≥ 10^24 l_P^3.
3. For the same species, the "Planck-scale mass" clause gives M ≤ 10 m_P. Let K = 10^23 l_P^3 / m_P. Then M·K ≤ 10^24 l_P^3 ≤ V.
4. Multiply by the number density, which is non-negative, and sum over species. Every term with n_i M_i becomes a term with n_i V_i, so ρ_Rem·K ≤ (total remnant interior volume density).
5. The "some or all of the dark matter" clause gives ρ_DM/100 ≤ ρ_Rem. So (ρ_DM/100)·K = 10^21 l_P^3 ρ_DM / m_P is at most the total interior volume density.

## Why the hypothesis is needed

The proof uses three separate parts of the claim together:
- remnants carry a non-negligible share of the dark matter;
- each remnant has Planck-scale mass;
- each remnant has a huge interior that grows as m0^4.

If any one of these is dropped, the inequality can fail. In the world `wNo`, the same macroscopic holes evaporate but leave nothing behind. The interior volume density there is 0, while ρ_DM > 0, so the Result fails. An ordinary Planck-mass relic, or any light dark-matter particle, would give the same mass bookkeeping without the volume. That is exactly the case where this bound breaks.

```lean
open Classical in
/-- Present density of interior volume carried by white-hole remnants that
formed from evaporated holes and still exist today (volume per unit space). -/
def remVolDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

def Result (w : World) : Prop :=
  10 ^ 21 * w.lP ^ 3 * w.rhoDM / w.mP ≤ remVolDens w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The headline claim, "at least 10^21 Planck volumes of white-hole interior per Planck mass of dark matter," says the same thing as `10^21 lP^3 rhoDM/mP ≤ remVolDens w`. The other prose ("dark in the ordinary sense", "does not depend on the mass spectrum") either repeats hypothesis clauses or is a true remark about the bound. It does not add a stronger claim. One small overreach: "if any one of these is dropped, the inequality can fail" is only shown for `wNo`, where all three clauses are dropped together. That sentence is in the explanation, not in the claim, so I still count this as a match.

**From the wild part.** NO. The Result is a restatement. The Hypothesis already assumes, species by species, that V ≥ (m0/mP)^4 lP^3, that M ≤ 10 mP, and that ρ_Rem ≥ ρ_DM/100. The Result just multiplies these stipulated bounds together and sums them. No physics is derived. Every number in the bound comes from choices the formalizer made:
- 10^24 comes from the modelling floor m0 ≥ 10^6 mP, which sits in `World.macroscopic` and is not part of the hypothesis. A floor of 10^7 would give 10^25.
- The factor 1/10 comes from the arbitrary "≤ 10 mP" cap.
- The factor 1/100 comes from the arbitrary "≥ 1%" reading of "some".

So the exponent "21" is an artifact of encoding choices, not a prediction. The only real content is "huge interior per unit mass, times remnants being a fraction of DM, gives a lot of interior volume per unit DM mass." Rovelli–Vidotto say exactly this in words: Planck-mass remnants with huge interiors make up the dark matter. The m^4 volume scaling was also written into the hypothesis rather than derived. In the literature the m^4 is the remnant lifetime, while the interior volume grows with time (Christodoulou–Rovelli V ∼ m²v). Using the volume scaling in the Lean model is therefore an extra modelling assumption on top of the source paper. On top of that, `remVolDens` is a sum of Planck-scale interior volumes per unit external volume. It is not an observable quantity and its physical meaning is unclear, so the "result" has no testable content.

**Novelty.** Search: "white hole remnants dark matter large interior volume per Planck mass Rovelli Vidotto m^4". The Rovelli–Vidotto papers already state the idea that dark matter consists of Planck-mass white holes with very large interiors. They also give the m_o^4 lifetime scaling and the fact that the interior volume keeps growing. I found no explicit "volume per Planck mass" number, but that number is just arithmetic on the encoding's thresholds, so it isn't a new finding. A critical follow-up (2101.01949) also argues that the scenario fails in standard cosmology, especially under inflation.
Sources: [arXiv:1804.04147](https://arxiv.org/pdf/1804.04147), [arXiv:1804.04147v2](https://arxiv.org/pdf/1804.04147v2), [arXiv:1805.03872v2](https://arxiv.org/abs/1805.03872v2), [Closer look at white hole remnants, 2101.01949](https://ar5iv.labs.arxiv.org/html/2101.01949)

**Verdict:** Not worth keeping. It is a tautological product of the encoded clauses with a made-up exponent.
