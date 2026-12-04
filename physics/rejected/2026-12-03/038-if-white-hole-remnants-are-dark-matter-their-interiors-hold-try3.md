# If white-hole remnants are dark matter, their interiors hold at least 10^21 Planck cells per Planck mass of dark matter

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [038-if-white-hole-remnants-are-dark-matter-their-interiors-hold-try3.lean](038-if-white-hole-remnants-are-dark-matter-their-interiors-hold-try3.lean)

## Result
Add up the interior volume of every white-hole remnant that exists today, per unit of ordinary cosmological volume. This total is at least

  10^21 · ρ_DM · l_P^3 / m_P.

Measure the interior volume in Planck cells (units of l_P^3) and the dark-matter density in Planck masses. Then the hidden interiors contain at least 10^21 Planck cells for each Planck mass of dark matter in the universe. A gas of featureless Planck-mass particles with the same density would have only about one such cell per particle. Remnant dark matter is different: it stores a geometric volume, and so an information capacity, more than twenty orders of magnitude larger than its mass suggests.

## How it follows from the hypothesis
1. Take any species whose term counts toward ρ_rem: it has evaporated, ended as a white hole, and still exists today. Because it has evaporated, the hypothesis gives remMass ≤ 10 m_P and remVol ≥ (m0/m_P)^4 l_P^3.
2. Since m0 ≥ 10^6 m_P, we have m0/m_P ≥ 10^6, so (m0/m_P)^4 ≥ 10^24. Therefore remVol ≥ 10^24 l_P^3.
3. Putting these together for that species: 10^23 l_P^3 · n_i · remMass_i ≤ 10^24 l_P^3 · m_P · n_i ≤ m_P · n_i · remVol_i. A species that does not count contributes 0 on both sides.
4. Summing over species: 10^23 l_P^3 · ρ_rem ≤ m_P · (interior volume density).
5. The hypothesis says ρ_rem ≥ ρ_DM/100. Substituting gives 10^21 ρ_DM l_P^3 ≤ m_P · (interior volume density).

## Why the hypothesis is needed
Two parts of the hypothesis drive the bound. First, the remnants must be tiny on the outside (Planck mass, at most 10 m_P). Second, they must be enormous on the inside (volume growing like (m0/m_P)^4). The bound is the ratio of these two. Ordinary remnants or relics with no interior-volume scaling do not satisfy it. Neither does a universe without remnant dark matter. In the world that is identical to `wNo` except that it has no primordial species, the interior volume density is 0 while ρ_DM = 1, so `Result` fails.

```lean
open Classical in
/-- Present density of interior volume hidden inside white-hole remnants
that formed from evaporated holes and still exist today. -/
def interiorDensity (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

/-- The remnants hide at least 10^21 Planck volumes of interior per Planck
mass of dark matter. -/
def Result (w : World) : Prop :=
  10 ^ 21 * w.rhoDM * w.lP ^ 3 ≤ w.mP * interiorDensity w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` says 10^21 · ρ_DM · l_P^3 ≤ m_P · interiorDensity. The English says the same thing: at least 10^21 Planck volumes of interior per Planck mass of dark matter. `interiorDensity` counts only remnants that formed from evaporated holes and still exist today, and the English says the same. Two lines go further than `Result`: the comparison with "a gas of featureless Planck-mass particles" and the phrase "information capacity". Neither is in the formal statement, so I read them as commentary, not as claims. They are borderline, but they don't change the headline claim.
- **FROM_WILD.** `Result` is a one-line combination of three conditions the author wrote into `Hypothesis`, plus one modelling assumption:
  - remMass ≤ 10 m_P (a threshold the author picked);
  - remVol ≥ (m0/m_P)^4 l_P^3 (written directly into the hypothesis);
  - ρ_rem ≥ ρ_DM/100 (another chosen threshold);
  - m0 ≥ 10^6 m_P (the `macroscopic` modelling assumption in `World`).

  The number 10^21 is just 10^24 / 10 / 100. It comes entirely from the cutoffs 10^6, 10× and 1% that the formalizer chose, not from Rovelli–Vidotto physics. Change any of those cutoffs and the "result" changes with it. The "huge interior per unit mass" conclusion is the hypothesis's own "Planck mass outside, huge volume inside" clause restated as a ratio, with only bookkeeping (summing over species) added. The step from "every remnant is huge inside" to "dark matter has a huge interior per unit mass" needs only the 1% fraction, so the wild content passes straight through. This is a restatement, so FROM_WILD is NO.
- **NOVELTY.** The qualitative claim is the premise of the source program, not a new consequence. Rovelli–Vidotto describe the remnants as Planck-size white holes "with a large interior" that can hold the information of the hole they came from. The τ ∼ m_o^4 lifetime scaling is theirs, and the large-interior-volume idea traces back to Christodoulou–Rovelli's "How big is a black hole?". The specific number 10^21 is an artifact of the chosen thresholds and has no physical content of its own. My search didn't turn up a source that states the volume itself scales as m^4.
- **Verdict.** Not worth keeping: it is arithmetic on the hypothesis's own conditions, and the qualitative claim is already in the literature.
- **Search run:** "Rovelli Vidotto white hole remnants dark matter large interior volume information m^4".

Sources:
- [arXiv 1805.03872 ,  Small black/white hole stability and dark matter](https://arxiv.org/abs/1805.03872v2)
- [arXiv 1804.04147 ,  White-hole dark matter and the origin of past low-entropy](https://arxiv.org/abs/1804.04147v3)
- [ar5iv 1804.04147](https://ar5iv.labs.arxiv.org/html/1804.04147)
- [arXiv 1805.03224 ,  Pre-big-bang black-hole remnants and dark matter](https://arxiv.org/abs/1805.03224v2)
- [Rovelli talk, CERN indico](https://indico.cern.ch/event/1203470/contributions/5904977/attachments/2858750/5001067/Carlo.pdf)
