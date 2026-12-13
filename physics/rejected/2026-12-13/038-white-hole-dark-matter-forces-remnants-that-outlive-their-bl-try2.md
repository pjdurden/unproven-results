# White-hole dark matter forces remnants that outlive their black-hole phase and pack at least 10^23 Planck volumes per Planck mass

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-forces-remnants-that-outlive-their-bl-try2.lean](038-white-hole-dark-matter-forces-remnants-that-outlive-their-bl-try2.lean)

## Result
Assume evaporated primordial holes become white-hole remnants that make up at least 1% of the dark matter. Then two things follow.

1. At least one primordial species has already finished evaporating and become a white hole. White-hole dark matter cannot be only a promise about the future.
2. Take any species that has finished evaporating, with initial mass m0 and Hawking evaporation time t_evap. Its remnant satisfies four bounds:
   - (a) Its lifetime τ satisfies m0 · t_evap ≤ 5120 π m_P · τ. The white-hole phase outlasts the black-hole phase by a factor of at least m0/(5120 π m_P), and this factor grows with the hole's mass.
   - (b) In particular, τ > 48 · t_evap. Every remnant lives at least 48 times longer than the black hole that produced it.
   - (c) Its interior volume per unit mass is at least 10^23 l_P^3 per Planck mass: 10^23 l_P^3 · M_rem ≤ m_P · V_rem. Remnants are bigger on the inside by at least 23 orders of magnitude, in a mass-normalised sense.
   - (d) Its mass is at most 10^-5 of the initial mass. At least 99.999% of each hole's mass was radiated away before the transition.

## How it follows from the hypothesis
1. Suppose no species with index below n has evaporated into a white hole. Then every term in the sum defining ρ_rem has a false condition, so ρ_rem = 0. That contradicts ρ_DM/100 ≤ ρ_rem with ρ_DM > 0. So some species has evaporated and is a white hole.
2. Fix an evaporated species and write m0 = x · m_P. The `macroscopic` field gives x ≥ 10^6. The Hawking law becomes t_evap = 5120 π t_P x^3.
3. The hypothesis gives the Rovelli–Vidotto lifetime τ ≥ t_P x^4. So m0 · t_evap = 5120 π m_P (t_P x^4) ≤ 5120 π m_P τ. This is (a).
4. Since π ≤ 4, we have 48 · 5120 π ≤ 983040 < 10^6 ≤ x. So 48 · t_evap = (48 · 5120 π)(t_P x^3) < x · t_P x^3 = t_P x^4 ≤ τ. This is (b).
5. From x ≥ 10^6 we get x^4 ≥ 10^24. The hypothesis gives V_rem ≥ x^4 l_P^3 and M_rem ≤ 10 m_P. Chaining these: 10^23 l_P^3 M_rem ≤ 10^24 l_P^3 m_P ≤ m_P x^4 l_P^3 ≤ m_P V_rem. This is (c).
6. M_rem ≤ 10 m_P and m0 ≥ 10^6 m_P give 10^5 M_rem ≤ m0. This is (d).

## Why the hypothesis is needed
Nothing in a World says what an evaporated hole becomes, so nothing outside the hypothesis forces any remnant at all.

- The witness is `wNo`: the same 10^6-Planck-mass population, which has evaporated, but leaves no remnant.
- In `wNo` no species ends as a white hole, so the first clause of Result already fails.
- Even setting that clause aside, `wNo` has remnant lifetime 0 while t_evap > 0, so (b) also fails.

The lifetime bounds come from the m^4 white-hole lifetime, which is specific to this hypothesis. The volume bound comes from combining the huge-interior claim with the Planck-mass cap. Neither the Hawking law nor the macroscopic assumption gives these on its own.

```lean
/-- White-hole dark matter forces (1) some species has already evaporated into a
white hole, and (2) for every evaporated species the remnant outlives the
black-hole phase by the factor m0/(5120 π m_P), hence by more than 48, carries at
least 10^23 Planck volumes per Planck mass, and keeps at most 10^-5 of the
initial mass. -/
def Result (w : World) : Prop :=
  (∃ i, i < w.n ∧ w.evaporated i ∧ w.fate i = EndState.whiteHole) ∧
  ∀ i, i < w.n → w.evaporated i →
    w.m0 i * w.evapTime i ≤ 5120 * Real.pi * w.mP * w.remLife i ∧
    48 * w.evapTime i < w.remLife i ∧
    10 ^ 23 * w.lP ^ 3 * w.remMass i ≤ w.mP * w.remVol i ∧
    10 ^ 5 * w.remMass i ≤ w.m0 i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English text says what Result says. Part 1 is the existence of an evaporated white-hole species, and items (a)–(d) map one-to-one onto the four conjuncts. "At least 99.999% radiated away" is the same statement as 10^5·M_rem ≤ m0. "Factor grows with mass" is a comment on (a), not an extra claim. One wording problem: "before the transition" goes slightly beyond Result, which only bounds the remnant mass and says nothing about timing. This doesn't change the verdict.

**FROM_WILD: NO.** Every conjunct comes from plugging the hypothesis's encoded inequalities into the `macroscopic` modelling assumption and doing simple arithmetic.
- (a) is just the encoded τ ≥ t_P·x⁴ bound multiplied by m0 and rewritten using the Hawking formula. The ratio of an m⁴ lifetime to an m³ evaporation time is m/m_P, up to the 5120π factor. That comparison was the whole point of the Rovelli–Vidotto and Haggard–Rovelli scaling.
- (b) "48×" and (c) "10^23 per Planck mass" contain no physics. They are artifacts of the arbitrary cutoff x ≥ 10^6 in the `macroscopic` field (48·5120·4 < 10^6, and 10^24/10). Change the cutoff and the numbers change.
- (d) needs only the mass cap of 10 m_P and the cutoff. The cap is an encoding choice, not the wild idea.
- Part 1 is a trivial nonemptiness step: a sum that must be at least 1% of a positive number has a nonzero term.

So the hypothesis is used only as a list of inequalities to be instantiated. Result restates the hypothesis's own clauses at a numerical threshold the modelling chose. Nothing here depends on the actual wild claim, that dark matter *is* these remnants, beyond "some remnant exists". The `wNo` counterexample only shows that the hypothesis is non-vacuous, not that the result has any depth.

**NOVELTY: KNOWN.** The literature has the same comparison: remnants have Planck mass, an m⁴ lifetime against Hawking's m³ evaporation time (so they last about m/m_P times longer), and a huge interior volume that is conserved through the transition. The specific constants 48 and 10^23 aren't in those papers, but they come from the encoding, not from new content. A 2025 preprint even argues the lifetime scales as M⁵ rather than M⁴, which makes the encoded exponent a contested choice rather than a solid input.

Search: "white hole remnant lifetime m^4 longer than Hawking evaporation time m^3 interior volume Planck mass remnant".

Sources:
- [White Holes as Remnants: A Surprising Scenario for the End of a Black Hole (arXiv:1802.04264)](https://arxiv.org/pdf/1802.04264)
- [Closer look at white hole remnants (arXiv:2101.01949)](https://arxiv.org/pdf/2101.01949)
- [The lifetime of white hole remnants is M^5 (arXiv:2504.05492)](https://arxiv.org/pdf/2504.05492)
- [Planck stars, White Holes, Remnants and Planck-mass quasi-particles (arXiv:2407.09584)](https://arxiv.org/pdf/2407.09584)
- [Rovelli–Vidotto 2018 (arXiv:1805.03872)](https://arxiv.org/abs/1805.03872)

Verdict: not worth keeping.
