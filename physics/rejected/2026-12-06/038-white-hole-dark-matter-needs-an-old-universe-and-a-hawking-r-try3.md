# White-hole dark matter needs an old universe and a Hawking-radiation budget at least 999 times the dark matter

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-needs-an-old-universe-and-a-hawking-r-try3.lean](038-white-hole-dark-matter-needs-an-old-universe-and-a-hawking-r-try3.lean)

## Result
In any world where the hypothesis holds, two things follow:

1. The universe is older than 5120·π·10^18 Planck times.
2. The parent black holes have already radiated away, through Hawking evaporation, a mass per unit present volume of at least 999 times the observed dark-matter density.

Remnants can exist only where a black hole has already evaporated. That puts a floor on the cosmic age. It also means the dark matter is a tiny leftover of a much larger mass that has already been radiated.

## How it follows from the hypothesis
1. The hypothesis says remnants make up at least 1% of the dark matter, and the dark-matter density is positive. So `rhoRem > 0`.
2. Only species that have finished evaporating count toward `rhoRem`. If no species had evaporated, every term would be zero and `rhoRem = 0`. So some species `i` has evaporated, meaning `evapTime i < tUniv`.
3. Every species starts out macroscopic, so `m0 i / mP ≥ 10^6`. Cubing gives `(m0 i/mP)^3 ≥ 10^18`, so `evapTime i ≥ 5120 π t_P 10^18`. Combined with step 2, `tUniv > 5120 π 10^18 t_P`.
4. Take each species term by term. If a species has evaporated, the hypothesis caps its remnant mass at 10 m_P, while its initial mass is at least 10^6 m_P. So the mass it radiated, `m0 - remMass`, is at least 99999 times `remMass`. Multiplying by the number density (which is nonnegative) gives the bound for each term in the sum. Species that have not evaporated contribute 0 to both sides.
5. Adding the terms gives radiated mass ≥ 99999 · `rhoRem`. Remnants are at least 1% of the dark matter, so radiated mass ≥ 999.99 · `rhoDM` ≥ 999 · `rhoDM`.

## Why the hypothesis is needed
Without the hypothesis, nothing ties the dark matter to evaporated holes. Take a world identical to the remnant-free population, but with present age 1 Planck time. No hole has evaporated, so the radiated mass is 0, which is below 999 · `rhoDM`. The age bound also fails, since 5120·π·10^18 > 1. The hypothesis rules this world out: it requires a positive remnant density, which can only come from holes that have finished evaporating. That forces both the age bound and the radiated mass.

```lean
open Classical in
/-- Mass per unit present volume radiated away by all species that have
finished Hawking evaporation: initial mass minus end-state mass. -/
def radiated (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n,
    if w.evaporated i then w.numDens i * (w.m0 i - w.remMass i) else 0

/-- The universe is older than 5120 π 10^18 Planck times, and the mass already
radiated by evaporated holes is at least 999 times the dark-matter density. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧ 999 * w.rhoDM ≤ radiated w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. Part 1 is the age floor `tUniv > 5120·π·10^18·tP`. Part 2 is `radiated ≥ 999·rhoDM`. The extra line, that dark matter is "a tiny leftover of a much larger mass", is commentary and doesn't claim anything beyond the Result. The "Why the hypothesis is needed" counterexample (wNo with tUniv = 1) is a valid world and does break Result.

- **Not from the wild part.** Only three clauses of the hypothesis are used:
  1. `rhoRem ≥ rhoDM/100 > 0`, so some species has evaporated.
  2. `remMass ≤ 10·mP`.
  3. `rhoDM = rhoRem + rhoOther`, which is barely used.

  The rest comes from the modelling assumptions. The `macroscopic` axiom (m0 ≥ 10^6 mP) and the hard-coded Hawking law give both conclusions by simple arithmetic: (10^6)^3 = 10^18 for the age, and (10^6 − 10)/10 ≈ 10^5 for the mass ratio, which the 1% cap brings down to about 999. The wild content of Rovelli–Vidotto is never used: tunnelling to a white hole, lifetime ∝ m0^4, interior volume ∝ m0^4, and zero cross-section. Any model where Planck-mass relics of evaporated holes are at least 1% of dark matter (MacGibbon 1987, or a generic stable-relic model) gives the same theorem.

  The numbers 10^18 and 999 come from the arbitrary 10^6 mP cutoff in `World.macroscopic`. They are not physics. With a 10^3 mP floor you would get 10^9 and about 0.99 instead. So Result is a restatement of "relic dark matter from evaporated macroscopic primordial black holes requires that those holes have already evaporated and that most of their mass was radiated away", with numbers that are artefacts of the model.

- **Novelty.** This is textbook material on Planck-relic dark matter. MacGibbon's 1987 Nature paper proposed Planck-mass remnants of evaporated primordial black holes as dark matter. Reviews such as Carr et al. constrain relics by initial versus relic mass and require evaporation before today; t_evap ∝ M³ < t₀ is the standard condition. Rovelli–Vidotto 1805.03872 assumes the same thing. The large radiated-energy budget is the familiar point that the relic abundance is set by the initial abundance β multiplied by the ratio m_relic/M_initial.
  - Searched: "Planck mass relics primordial black hole evaporation dark matter constraint initial mass radiated energy MacGibbon 1987". The search didn't surface the explicit energy-budget equations, but the bound is a direct consequence of the standard relation above.

Verdict: discard. The theorem is correctly stated but trivial, it doesn't depend on the wild part of the hypothesis, its constants come from the 10^6 cutoff, and the physics is already known.

Sources:
- [MacGibbon 1987, Nature](https://www.nature.com/articles/329308a0.pdf)
- [Carr et al., Constraints on Primordial Black Holes (2002.12778)](https://arxiv.org/pdf/2002.12778)
- [Carr, Kühnel, Sandstad, PBHs as Dark Matter (1607.06077)](https://arxiv.org/pdf/1607.06077)
- [New cosmological constraints on PBHs (0912.5297)](https://arxiv.org/pdf/0912.5297)
- [PBHs as Dark Matter Candidates (2110.02821)](https://arxiv.org/pdf/2110.02821)
- [Rovelli & Vidotto (1805.03872)](https://arxiv.org/abs/1805.03872)
