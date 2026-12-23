# Remnant dark matter needs many evaporated holes and a universe older than 5120π·10^18 Planck times

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [038-remnant-dark-matter-needs-many-evaporated-holes-and-a-univer-try1.lean](038-remnant-dark-matter-needs-many-evaporated-holes-and-a-univer-try1.lean)

## Result
Assume white-hole remnants make up at least 1% of the dark matter. Then two things follow:

1. **Number density bound.** The total present number density N_evap of primordial-hole species that have already finished evaporating satisfies

   ρ_DM ≤ 1000 m_P · N_evap.

   So remnants must be extremely numerous: at least one evaporated hole per 1000 Planck masses of dark matter.
2. **Age bound.** The universe must be older than 5120 π · 10^18 Planck times. This is the shortest possible Hawking lifetime of a hole that started out macroscopic.

Neither bound holds by itself. A world with a young universe, where nothing has evaporated yet, violates both.

## How it follows from the hypothesis
1. **Termwise bound (`rhoRem_le`).** Take each species in the sum that defines ρ_rem. If it contributes, it has evaporated, so the hypothesis caps its remnant mass at 10 m_P. Its contribution is therefore at most 10 m_P times its number density. A species that does not contribute adds 0, which is at most the corresponding nonnegative term. Summing gives ρ_rem ≤ 10 m_P · N_evap.
2. **Density bound.** The hypothesis gives ρ_DM/100 ≤ ρ_rem. Combined with step 1, this gives ρ_DM ≤ 1000 m_P · N_evap.
3. **Some species has evaporated.** Since ρ_DM > 0, step 2 forces N_evap ≠ 0. A nonzero finite sum has a nonzero term, and a term can only be nonzero if its species has evaporated.
4. **Mass ratio.** Macroscopicity gives m0/m_P ≥ 10^6. Cubing this and multiplying by the positive factor 5120 π t_P gives an evaporation time of at least 5120 π t_P · 10^18.
5. **Age bound.** That species has evaporated, so its evaporation time is less than t_Univ. Chaining this with step 4 gives the strict age bound.

## Why the hypothesis is needed
Take a world whose present age is 1 Planck time and which has no hole species. It satisfies every structural axiom. But 5120 π · 10^18 t_P < t_Univ is false there, so Result fails. The bounds come only from requiring that dark matter consists of Planck-mass remnants of holes that have already evaporated.

```lean
open Classical in
/-- Total present number density of the species that have finished Hawking evaporating. -/
def World.evapNumDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

/-- The universe is older than the shortest possible evaporation time of a macroscopic
primordial hole, and the dark-matter density is at most 1000 Planck masses per
evaporated hole. -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  w.rhoDM ≤ 1000 * w.mP * w.evapNumDens
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Recommendation: don't keep this one.

**Match.** The English summary states the two conjuncts of Result: an age bound of 5120π·10^18 t_P < t_Univ, and ρ_DM ≤ 1000 m_P·N_evap. Saying remnants must be "extremely numerous" is just a gloss on the second one, so the claim is no stronger than Result.

**From the wild part: no.** Neither bound depends on the speculative physics (tunnelling, white holes, large interiors, long lifetimes, zero cross-section).
- **Density bound.** This is just arithmetic. The hypothesis caps each remnant at 10 m_P, which is an arbitrary formal choice, not a Rovelli–Vidotto result. It also requires remnants to be at least 1% of dark matter. Multiply the two and you get exactly the constant 1000. Any dark matter made of objects capped at mass M needs a number density of at least ρ/M. Nothing about white holes enters.
- **Age bound.** Some species must have evaporated, the modelling assumption makes every hole at least 10^6 m_P, and the Hawking law then puts a floor on its evaporation time. That floor is about 10^-38 s. The real universe is roughly 60 orders of magnitude older, so the bound says nothing physically. It is also no more than "evaporated" plus "macroscopic" plus the assumed Hawking formula.
- **Counterexample.** The claimed counterexample (a world with no holes and an age of 1 t_P) only shows that the hypothesis says *something* evaporated. It does not show the result rests on the wild content.

The result is a restatement of two parameters someone wrote into the formalisation, with no physics extracted from them.

**Novelty: known.** The number density that Planck-mass relics need in order to be the dark matter is a standard calculation in the relic literature, going back to MacGibbon and to Chen–Adler. Recent papers compute it explicitly, e.g. [Gaussian Planck Relics are Ruled-Out as Dark Matter by LIGO](https://arxiv.org/abs/2509.20533) and [Could Planck Star Remnants be Dark Matter?](https://arxiv.org/pdf/2506.03334). Requiring primordial black holes to have evaporated before today, i.e. a maximum formation mass, is also textbook. The search did not pull up Rovelli & Vidotto's own paper ([arXiv:1805.03872](https://arxiv.org/abs/1805.03872)), so I haven't checked how much of this they work out themselves.

Search: "Planck mass remnants dark matter number density evaporated primordial black holes Rovelli Vidotto white hole". Other results: [Regular black holes with gravitational self-energy as dark matter](https://arxiv.org/pdf/2509.13335), [Primordial black holes: constraints, potential evidence and prospects](https://arxiv.org/pdf/2601.06024), [Chen & Adler, gr-qc/0205106](https://arxiv.org/pdf/gr-qc/0205106), [arXiv:2209.11288](https://pdf.arxiv.org/pdf/2209.11288), [Leptogenesis and Planck-scale black hole remnants in a Pati-Salam cosmology](https://arxiv.org/pdf/2609.21745), [hep-ph/0104160](https://arxiv.org/pdf/hep-ph/0104160).
