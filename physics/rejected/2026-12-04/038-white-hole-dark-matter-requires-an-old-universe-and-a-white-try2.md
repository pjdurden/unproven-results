# White-hole dark matter requires an old universe and a white-hole phase at least 40 times longer than the black-hole phase

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-requires-an-old-universe-and-a-white-try2.lean](038-white-hole-dark-matter-requires-an-old-universe-and-a-white-try2.lean)

## Result
Suppose white-hole remnants of evaporated primordial black holes make up a non-negligible part of the dark matter. Then two things follow.

1. **The universe is old in Planck units.** Its present age is greater than 5120 π · 10^18 Planck times, which is about 1.6 × 10^22 t_P. Remnants form only after a hole has evaporated. A semiclassical hole of at least 10^6 Planck masses needs at least that long to evaporate.
2. **The white-hole phase outlasts the black-hole phase.** For every species that has finished evaporating, the white-hole remnant lives at least 40 times longer than the Hawking evaporation that produced it. The reason is that the Rovelli–Vidotto lifetime grows like m^4, while Hawking evaporation grows only like m^3. The ratio between the two therefore grows with the initial mass, and the macroscopic mass floor makes it larger than 40.

## How it follows from the hypothesis
1. Write x = m0/m_P. The macroscopic assumption 10^6 m_P ≤ m0 gives x ≥ 10^6 (`ratio_ge`).
2. So x^3 ≥ 10^18, and every species has t_evap = 5120 π t_P x^3 ≥ 5120 π · 10^18 t_P (`evap_ge`).
3. The hypothesis gives ρ_rem ≥ ρ_DM/100 > 0. So the sum defining ρ_rem has a nonzero term. That term's guard must hold, which means some species has already evaporated: t_evap < t_univ. Steps 2 and 3 together give t_univ > 5120 π · 10^18 t_P.
4. For each evaporated species, the hypothesis gives remLife ≥ t_P x^4 = x · (t_P x^3).
5. Since π ≤ 4, we have 40 · 5120 · π ≤ 819200 < 10^6 ≤ x. Therefore t_P x^3 (x − 204800 π) ≥ 0, so remLife ≥ t_P x^4 ≥ 40 · 5120 π t_P x^3 = 40 t_evap (`life_ge`).

## Why the hypothesis is needed
Nothing in a `World` says that any hole has evaporated. Nothing says that evaporation leaves a long-lived object either. Take the remnant-free population `wNo` and set the universe's age to one Planck time. That is a valid world: no hole has evaporated, and the dark matter is all "other". There, 5120 π · 10^18 t_P < t_univ fails. The age bound appears only once dark matter is required to include remnants of holes that have already evaporated. The factor-40 bound needs the hypothesis's m^4 lifetime law, which the `World` structure alone does not give.

```lean
/-- (1) The universe is older than 5120 π · 10^18 Planck times, and
(2) every already-evaporated species leaves an end-state object whose lifetime
is at least 40 times that species' Hawking evaporation time. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  ∀ i, i < w.n → w.evaporated i → 40 * w.evapTime i ≤ w.remLife i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I would not keep this.

**Match.** The English claim says the same thing as `Result`: the universe is older than 5120π·10¹⁸ t_P, and for every evaporated species, remLife ≥ 40·evapTime. One small looseness: the title calls it the "white-hole phase", but `Result` only talks about `remLife`, and that is a white-hole lifetime only because the hypothesis says so. Close enough.

**From the wild part: no.** Neither half of the result actually depends on the claim that remnants are white holes.

- **Part 1 (old universe).** The hypothesis is only used to say that something has already evaporated, because ρ_rem > 0 means some guarded term in the sum is nonzero. The age bound then comes entirely from the modelling assumption m0 ≥ 10⁶ m_P and the standard Hawking formula. Any assumption that "remnants of evaporated holes exist today" gives the same bound. The bound is just "a 10⁶ m_P hole needs about 10²² t_P to evaporate", with nothing about white holes, interior volume or dark matter.
- **Part 2 (factor 40).** This is the hypothesis's own lifetime bound, remLife ≥ t_P·x⁴, rewritten as x·(t_P·x³), plus the floor x ≥ 10⁶. The ratio x/(5120π) ≥ ~62 > 40 is arithmetic. The number 40 is not a prediction: it comes from the arbitrary 10⁶ floor in the model. It restates the assumed lifetime law.
- **The wild parts are never used.** The interior volume, zero cross-section, Planck mass and the dark-matter fraction (beyond being nonzero) play no role.

**Novelty: known.** Rovelli and Vidotto state this themselves. The black-hole phase scales as m³ and the white-hole phase as m⁴, and the white-hole phase is the longer one. Their cosmological window is exactly m⁴ ≥ T_H and m³ < T_H, which is this result with a weaker constant. The idea that remnants exist today only if their holes evaporated before now (so the universe is older than t_evap) is the m³ < T_H half of that same window.

Search: "Rovelli Vidotto white hole remnant lifetime m^4 longer than Hawking evaporation time m^3 dark matter".

Sources:
- [White-hole dark matter and the origin of past low-entropy (arXiv:1804.04147)](https://arxiv.org/abs/1804.04147v2) / [ar5iv](https://ar5iv.labs.arxiv.org/html/1804.04147)
- [Small black/white hole stability and dark matter (arXiv:1805.03872)](https://arxiv.org/abs/1805.03872v2)
- [Planck stars, White Holes, Remnants and Planck-mass quasi-particles (arXiv:2407.09584)](https://arxiv.org/pdf/2407.09584)
