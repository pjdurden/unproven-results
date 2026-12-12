# White-hole dark matter hides at least 10^21 Planck volumes of interior per Planck mass of dark matter, at a mean interior density of at most 10^-23 Planck density

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-hides-at-least-10-21-planck-volumes-o-try2.lean](038-white-hole-dark-matter-hides-at-least-10-21-planck-volumes-o-try2.lean)

## Result
Call a white-hole remnant *dark and alive* if it formed from a hole that has already evaporated, it still exists today, and its non-gravitational cross-section is zero. Let V_dark be the total interior volume of these remnants per unit volume of space: the sum over species of numDens · remVol.

If the hypothesis holds, then:

1. 10^23 · l_P^3 · ρ_rem ≤ m_P · V_dark. So the remnant dark matter, averaged over its own interiors, has density ρ_rem / V_dark ≤ 10^-23 m_P / l_P^3. Each object is Planck-mass and looks Planck-sized from outside, but on the inside it is at least 23 orders of magnitude more dilute than Planck density.
2. 10^21 · l_P^3 · ρ_DM ≤ m_P · V_dark. Every Planck mass of observed dark matter comes with at least 10^21 Planck volumes of hidden, gravitationally sealed interior.

## How it follows from the hypothesis
1. Pick a species i < n whose remnants are counted in ρ_rem: it has evaporated, became a white hole, and survives today. The hypothesis gives remCross_i = 0, so the species is also counted in V_dark. A species that ρ_rem does not count is not counted in V_dark either, because V_dark's condition is stricter. So the two sums can be compared term by term.
2. Write x = m0_i / m_P. The `macroscopic` assumption gives x ≥ 10^6, so x^4 ≥ 10^24.
3. The hypothesis caps the remnant's mass at remMass_i ≤ 10 m_P. It also gives a huge interior, remVol_i ≥ x^4 l_P^3. Together: 10^23 l_P^3 remMass_i ≤ 10^24 m_P l_P^3 ≤ m_P x^4 l_P^3 ≤ m_P remVol_i.
4. Multiply by numDens_i ≥ 0 and sum over species. This gives part 1.
5. The hypothesis says remnants are at least 1% of dark matter, so ρ_DM/100 ≤ ρ_rem. Combining that with part 1 gives part 2.

## Why the hypothesis is needed
The previous attempt only used the fact that remnants are Planck-mass relics. This result also needs the white-hole-specific claims: the huge interior volume, the zero cross-section (darkness), and survival until today.

To show this, `needs` uses a world identical to the satisfying world except that each relic's interior is only one Planck volume. That is an ordinary Planck relic that still makes up all the dark matter. There V_dark ≤ 1 while ρ_DM = 1, so 10^21 ≤ V_dark fails. A Planck-mass relic, a stable remnant or a MacGibbon relic does not give the result. Only the Rovelli–Vidotto interior, scaling as (m0/m_P)^4, does.

```lean
open Classical in
/-- Present total interior volume, per unit volume of space, of white-hole
remnants that formed from evaporated holes, still exist today, and have zero
non-gravitational cross-section. -/
def World.darkVol (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if (w.evaporated i ∧ w.fate i = EndState.whiteHole ∧
        w.tUniv < w.evapTime i + w.remLife i) ∧ w.remCross i = 0
    then w.numDens i * w.remVol i else 0

def Result (w : World) : Prop :=
  10 ^ 23 * w.lP ^ 3 * w.rhoRem ≤ w.mP * w.darkVol ∧
  10 ^ 21 * w.lP ^ 3 * w.rhoDM ≤ w.mP * w.darkVol
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** Both parts of Result say what the English says. Part 1 is 10^23 l_P^3 ρ_rem ≤ m_P V_dark, and part 2 is 10^21 l_P^3 ρ_DM ≤ m_P V_dark. The units check out: V_dark is numDens·remVol, which has no dimensions, so both sides are masses. Two small points. Turning part 1 into "mean density ≤ 10^-23 Planck density" quietly divides by V_dark, which needs V_dark > 0. That holds when ρ_rem > 0, and ρ_rem > 0 follows from ρ_DM > 0 and the 1% clause, so it's fine. The commentary goes further than Result: "looks Planck-sized from outside" is not stated anywhere, and "only the Rovelli–Vidotto interior gives the result" overreaches what the `needs` counterexample shows. The formal claim itself is faithful.
- **FROM_WILD: NO.** The Result just rearranges numbers that the Lean Hypothesis put in by hand:
  - remVol ≥ (m0/m_P)^4 l_P^3 is assumed outright.
  - remMass ≤ 10 m_P is assumed.
  - m0 ≥ 10^6 m_P comes from the `macroscopic` modelling choice.
  - Dividing gives volume per mass ≥ 10^24/10 = 10^23 l_P^3/m_P. Part 2 then just multiplies by the 1% clause, losing a factor of 100.
  
  No physics happens in between. It is a restatement of "Planck mass + huge interior ⇒ low mean interior density", with the size of the bound set entirely by the arbitrary 10^6 cutoff. The real figure would differ: holes that finish evaporating by today start at m0 ~ 10^15 g ~ 10^20 m_P, so the true bound is far larger and the 10^21 number has no physical meaning. The `needs` test only shows that the volume conjunct is used. It does not show anything non-trivial follows from it. The darkness and survival conjuncts serve only to match the filter in V_dark's definition, so they are decorative.
- **NOVELTY: KNOWN.** The idea that a Planck-mass white hole has a huge interior, with size set by the initial mass, is the core of Rovelli–Vidotto. They give the white-hole lifetime as τ ~ m0^4, and say the interior volume grows with the time since collapse, so it can be huge while the mass and horizon area are Planck-scale. They also discuss the number density this implies for dark matter (about one remnant per 10^4 km^3 locally). A low mean interior density is the obvious consequence and contains nothing new.
- **Search:** "Rovelli Vidotto white hole remnant interior volume m^4 dark matter Planck mass large interior".
- **Verdict: not worth keeping.** It is a tautological rearrangement of the encoded hypothesis, and its headline number is an artifact of the modelling cutoff.

Sources:
- [arXiv:1805.03872 – Small black/white hole stability and dark matter](https://arxiv.org/abs/1805.03872v2)
- [arXiv:1804.04147 – White-hole dark matter and the origin of past low-entropy](https://arxiv.org/abs/1804.04147v3) ([ar5iv](https://ar5iv.labs.arxiv.org/html/1804.04147))
- [arXiv:1802.04264 – Bianchi et al., black-to-white tunnelling](https://arxiv.org/pdf/1802.04264v1)
- [arXiv:2407.09584 – 2024 review](https://pdf.arxiv.org/pdf/2407.09584)
