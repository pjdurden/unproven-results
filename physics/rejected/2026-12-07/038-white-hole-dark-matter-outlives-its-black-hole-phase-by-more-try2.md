# White-hole dark matter outlives its black-hole phase by more than 40 times and hides a large interior volume

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-outlives-its-black-hole-phase-by-more-try2.lean](038-white-hole-dark-matter-outlives-its-black-hole-phase-by-more-try2.lean)

## Result
Assume every evaporated primordial hole has become a Rovelli–Vidotto white hole. Then two things follow.

1. **Lifetime.** Every remnant lives more than 40 times longer than its parent black hole took to evaporate: remLife > 40 · t_evap. So the slow white-hole phase lasts much longer than the black-hole phase.
2. **Hidden volume.** Count the interior volumes of all surviving remnants per unit of ordinary space. That total is at least 10^21 · l_P^3 · ρ_DM / m_P. The bound depends only on the observed dark-matter density.

## How it follows from the hypothesis
1. **The parent hole's size.** The `macroscopic` assumption gives x := m0/m_P ≥ 10^6 (`ratio_ge`).
2. **The exponents 3 and 4.** Evaporation time is 5120π t_P x^3. The Rovelli–Vidotto lifetime is at least t_P x^4, which equals x · (t_P x^3). Since π ≤ 4, we get 40 · 5120 · π ≤ 819200 < 10^6 ≤ x. Multiplying by t_P x^3 > 0 gives 40 · t_evap < t_P x^4 ≤ remLife (`life_bound`).
3. **Volume per surviving remnant.** Write n for its number density. From x ≥ 10^6 we get x^4 ≥ 10^24 (`pow4_ge`). The hypothesis gives remVol ≥ x^4 l_P^3, so remVol ≥ 10^24 l_P^3.
4. **Mass per surviving remnant.** The hypothesis gives remMass ≤ 10 m_P. Combining with step 3, (10^23 l_P^3/m_P) · n · remMass ≤ 10^24 l_P^3 · n ≤ n · remVol.
5. **Summing.** Add step 4 over all species that count toward ρ_rem. This gives (10^23 l_P^3/m_P) · ρ_rem ≤ (interior-volume density) (`vol_bound`).
6. **The dark-matter share.** The hypothesis gives ρ_rem ≥ ρ_DM/100. Substituting turns the left side into 10^21 l_P^3 ρ_DM / m_P.

## Why the hypothesis is needed
In world `wNo`, the same 10^6 Planck-mass holes evaporate but leave nothing behind, and all dark matter is something else. There the remnant lifetime is 0, which is less than 40 · t_evap > 0. The interior-volume density is also 0, which is less than 10^21. Without the white-hole fate, the m^4 lifetime and the m^4 interior volume, there is no remnant phase and no hidden volume.

```lean
open Classical in
/-- Present total interior volume, per unit ordinary volume, of the
white-hole remnants that formed from evaporated holes and still exist. -/
def World.remVolDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

/-- Each end-state object of an evaporated hole outlives the black-hole phase
by more than a factor 40, and the surviving remnants carry an interior volume
density of at least 10^21 l_P^3 ρ_DM / m_P. -/
def Result (w : World) : Prop :=
  (∀ i, i < w.n → w.evaporated i → 40 * w.evapTime i < w.remLife i) ∧
  10 ^ 21 * w.lP ^ 3 * w.rhoDM / w.mP ≤ w.remVolDens
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what Result says. Both parts line up: (1) for every evaporated species, remLife > 40·t_evap; (2) remVolDens ≥ 10^21 l_P^3 ρ_DM/m_P. It doesn't claim more than that.
- **FROM_WILD.** The wild idea is that black holes tunnel into white holes that make up dark matter. The proof never uses that idea. It only reuses numbers the hypothesis writes down as clauses, combined with the `macroscopic` modelling assumption.
  - **Lifetime part.** The hypothesis states lifetime ≥ t_P x^4. Evaporation time is 5120π t_P x^3. So remLife/t_evap ≥ x/(5120π). With x ≥ 10^6, this ratio exceeds 40. The factor 40 isn't physics. It just comes from comparing the arbitrary 10^6 cutoff with 5120π. It's the known m^4 vs m^3 comparison, restated with a number attached.
  - **Volume part.** The hypothesis stipulates remVol ≥ x^4 l_P^3 and remMass ≤ 10 m_P. With ρ_rem ≥ ρ_DM/100, the result is 10^24 / 10 / 100 = 10^21. These are only the hypothesis's own assumed bounds multiplied together, then summed with a finite sum.
  - **Why `wNo` doesn't help.** Showing the result fails without the hypothesis only proves the assumed numbers matter. It doesn't show anything follows from tunnelling or from white holes as dark matter. Any remnant model with the same m^4 lifetime and volume bounds would give the same result.
  - **Verdict.** This is a restatement of the hypothesis with arithmetic on top. Not worth keeping.
- **NOVELTY.** The τ_WH ~ m^4 vs τ_BH ~ m^3 comparison is stated directly in Rovelli–Vidotto's work on white-hole dark matter. Large interior volume and white holes as dark matter are the central claims of 1805.03872 and the follow-up papers. One search ("white hole remnants lifetime m^4 longer than evaporation time interior volume dark matter Rovelli Vidotto"). Sources:
  - [arXiv:1804.04147 – White-hole dark matter and the origin of past low-entropy](https://arxiv.org/abs/1804.04147v3)
  - [arXiv:1805.03872 – Small black/white hole stability and dark matter](https://arxiv.org/abs/1805.03872v2)
  - [arXiv:2207.06978](https://pdf.arxiv.org/pdf/2207.06978)
  - [arXiv:2407.09584 – Planck stars, white holes, remnants… (review)](https://arxiv.org/pdf/2407.09584)
