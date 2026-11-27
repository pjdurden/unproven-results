# White-hole dark matter hides at least 10^23 Planck volumes of interior per Planck mass

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-hides-at-least-10-23-planck-volumes-o-try2.lean](038-white-hole-dark-matter-hides-at-least-10-23-planck-volumes-o-try2.lean)

## Result
Define the interior volume density V_int: summed over every surviving white-hole remnant of an evaporated hole, number density times interior volume. The hypothesis forces

  V_int ≥ 10^21 · (l_P^3 / m_P) · ρ_DM.

Read in physical terms, every unit of observed dark-matter mass density comes with at least 10^21 Planck volumes of hidden interior per Planck mass. This holds whatever the remnants' formation masses are, and also when they are only 1% of the dark matter. The interior volume these objects hide is therefore fixed by the dark-matter density alone, and it is at least 10^23 times larger than the volume a Planck-density object of the same mass would take up.

## How it follows from the hypothesis
1. The `macroscopic` assumption gives m0/m_P ≥ 10^6 for every species, so (m0/m_P)^4 ≥ 10^24.
2. By the wild volume claim, every evaporated species has remVol ≥ (m0/m_P)^4 l_P^3 ≥ 10^24 l_P^3.
3. By the Planck-mass claim, remMass ≤ 10 m_P. So c · remMass ≤ 10^24 l_P^3 ≤ remVol, where c = 10^23 l_P^3 / m_P.
4. Multiplying by the nonnegative number density and comparing the two sums term by term over the same index set (surviving white-hole remnants of evaporated species) gives c · ρ_rem ≤ V_int.
5. The claim that remnants are at least 1% of dark matter (ρ_rem ≥ ρ_DM/100) then gives V_int ≥ c · ρ_DM/100 = 10^21 (l_P^3/m_P) ρ_DM.

## Why the hypothesis is needed
Without the white-hole claim, an evaporated hole can leave nothing behind. In the world `wNo`, the 10^6-Planck-mass holes evaporate with no remnant, so V_int = 0. Since ρ_DM > 0, the bound fails. The result also needs both of the hypothesis's large-scale claims together: the huge-interior scaling (m0/m_P)^4 and the Planck-scale remnant mass. Taken together they turn a mass budget into a volume budget. An ordinary Planck-mass relic model has no interior volume and gives no such bound.

```lean
open Classical in
/-- Present density of hidden interior volume: number density times interior
volume, summed over surviving white-hole remnants of evaporated holes. -/
def World.Vint (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i
    then w.numDens i * w.remVol i else 0

/-- The hidden interior volume density is at least 10^21 Planck volumes per
Planck mass of observed dark-matter density. -/
def Result (w : World) : Prop :=
  10 ^ 21 * w.lP ^ 3 / w.mP * w.rhoDM ≤ w.Vint
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The title says "at least 10^23 Planck volumes of interior per Planck mass". Result only proves 10^21 · (l_P³/m_P) · ρ_DM ≤ V_int, which is 100 times weaker. The body also says the interior is "at least 10^23 times larger than the volume a Planck-density object of the same mass would take up". That is a per-remnant statement, and Result doesn't say it at all. It only follows from the hypothesis's per-species clauses, not from the inequality as proved. Both are overclaims, so this is a NO.
- **FROM_WILD.** The result is a simple combination of conjuncts the hypothesis states directly:
  - interior volume ≥ (m0/m_P)⁴ l_P³, with m0 ≥ 10⁶ m_P coming from the *modelling* assumption `macroscopic`
  - remnant mass ≤ 10 m_P
  - ρ_rem ≥ ρ_DM/100

  Dividing the stated volume bound by the stated mass bound and scaling by the stated fraction is just a restatement of the hypothesis. Every number in it was put in by hand: the 10⁶, the 10, and the 1%. None of the physics produces them. The (m0/m_P)⁴ volume scaling is typed straight into the hypothesis, so the result derives nothing new about white holes. The `wNo` counterexample only shows that the conclusion goes away when the hypothesis is dropped, which is true of any restatement.
- **NOVELTY.** Rovelli and Vidotto, and Bianchi et al., already stress that these remnants have Planck-scale mass, a small horizon and a huge interior, so a large interior volume per unit of dark-matter mass is already in the literature. The paper also turns the local dark-matter density into a count of about one Planck-mass white hole per 10⁴ km³. The specific 10^21 number is just a product of the chosen bounds and has no physical meaning of its own.
- **Search:** "Rovelli Vidotto white hole remnants dark matter interior volume m^4 Planck mass large interior".
- **Verdict:** don't keep it.

Sources:
- [White-hole dark matter and the origin of past low-entropy (arXiv:1804.04147)](https://arxiv.org/pdf/1804.04147)
- [ar5iv version](https://ar5iv.arxiv.org/html/1804.04147)
- [arXiv:1805.03872](https://arxiv.org/abs/1805.03872v2)
- [Discover Magazine: When Black Holes Die, They Are Reborn As White Holes](https://www.discovermagazine.com/when-black-holes-die-they-are-reborn-as-white-holes-46476)
- [Rovelli CERN talk slides](https://indico.cern.ch/event/1203470/contributions/5904977/attachments/2858750/5001067/Carlo.pdf)
