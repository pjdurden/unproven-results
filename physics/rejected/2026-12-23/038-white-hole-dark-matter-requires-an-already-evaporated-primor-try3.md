# White-hole dark matter requires an already-evaporated primordial population with at least ρ_DM/(1000 n m_P) members per unit volume

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-requires-an-already-evaporated-primor-try3.lean](038-white-hole-dark-matter-requires-an-already-evaporated-primor-try3.lean)

## Result
Suppose white-hole remnants make up at least 1% of dark matter. Then at least one of the n primordial black-hole species must meet two conditions:

1. **It is light enough to have finished evaporating by today:** 5120 π t_P (m0/m_P)^3 < t_U. With real values this means m0 is below roughly 10^14 to 10^15 g.
2. **It is abundant:** its present number density is at least ρ_DM / (1000 n m_P).

So the hypothesis predicts a primordial population inside a specific mass window. The window runs from the macroscopic floor of 10^6 m_P up to the mass that evaporates in exactly the current cosmic age. The hypothesis also sets a minimum abundance for that population: with a single species, at least one object per 1000 Planck masses of dark matter. A side effect: since m0 ≥ 10^6 m_P, the universe must be older than 5120 π × 10^18 Planck times.

## How it follows from the hypothesis
1. Suppose the result fails. Then every species i < n that has evaporated satisfies 1000 n m_P numDens_i < ρ_DM.
2. **n must be positive.** If n = 0, the remnant density is an empty sum and equals 0. That contradicts ρ_DM/100 ≤ ρ_rem, because ρ_DM > 0.
3. **Each term in ρ_rem is below ρ_DM/(100 n).**
   - If the term is active (the species evaporated, became a white hole and still survives), the hypothesis caps the remnant mass at 10 m_P. So numDens_i · remMass_i · 100 n ≤ 1000 n m_P numDens_i < ρ_DM.
   - If the term is inactive, it is 0, which is also below ρ_DM/(100 n).
4. **Adding the n terms gives ρ_rem < n · ρ_DM/(100 n) = ρ_DM/100.** This contradicts the hypothesis's 1% clause.

## Why the hypothesis is needed
The result says a certain population exists. Nothing in the bare World structure forces any species to exist or to have evaporated. A world with no primordial species (n = 0) is a valid World, and the result fails there. The hypothesis supplies the two things that make the result true:
- Remnants carry a non-negligible share of ρ_DM, which forces an evaporated species that turns into white holes to exist.
- Each remnant is capped near the Planck mass, which turns a mass density into a lower bound on number density.

```lean
/-- Some primordial species has already finished Hawking evaporating today and is
abundant enough that its present number density is at least ρ_DM / (1000 n m_P). -/
def Result (w : World) : Prop :=
  ∃ i, i < w.n ∧ 5120 * Real.pi * w.tP * (w.m0 i / w.mP) ^ 3 < w.tUniv ∧
    w.rhoDM ≤ 1000 * (w.n : ℝ) * w.mP * w.numDens i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claim and points 1 and 2 say what Result says: there is some i < n with 5120π t_P (m0/m_P)^3 < t_U and ρ_DM ≤ 1000 n m_P numDens_i. The prose adds a few things Result does not state: the "10^14–10^15 g" figure, the mass "window" (its lower edge comes from the `macroscopic` field), and the "universe older than 5120π·10^18 t_P" side effect (Result plus `macroscopic`). These are labelled as commentary or consequences, not as Result itself, so I'm not counting them against the match. It is borderline, though.
- **FROM_WILD.** The proof uses only two parts of the hypothesis: the 1% clause (ρ_rem ≥ ρ_DM/100) and the mass cap (remMass ≤ 10 m_P). After that it is a counting argument: a mass density made of objects of at most 10 m_P implies a total number density of at least ρ_DM/(1000 m_P), and splitting that over n species gives the bound for at least one of them. The "already evaporated" condition does not come from the physics. It is built into the definition of `rhoRem`, which only sums over species that have evaporated. The parts that make the hypothesis wild play no role: tunnelling into white holes, the m⁴ lifetime, the huge interior volume, information storage, zero cross-section. The fate condition only acts as a filter on which terms count. Any "Planck-mass relics are ≥1% of DM" hypothesis would give the same result, including ordinary non-white-hole Planck relics, which is an old idea (MacGibbon 1987). So this is dimensional analysis on the premise "Planck-scale objects make up DM", not a consequence of the white-hole mechanism.
- **NOVELTY.** Rovelli and Vidotto do this estimate themselves. They give roughly one Planck-scale white hole per 10^4 km³ for the local DM density (that is n ≈ ρ_DM/m_P), and they tie the remnants to primordial holes that have evaporated, with production around reheating ([arXiv:1804.04147](https://arxiv.org/abs/1804.04147v3)). The companion paper is [arXiv:1805.03872](https://arxiv.org/abs/1805.03872v2). A 2021 critique works out the required abundance of remnants and the constraints from inflation in more detail ([arXiv:2101.01949](https://ar5iv.labs.arxiv.org/html/2101.01949)). A later review is [arXiv:2407.09584](https://arxiv.org/abs/2407.09584).
- **Verdict:** not worth keeping. Lean proves it correctly, but the result is a trivial, already-published number-density bound that does not depend on the speculative white-hole physics.
- **Search used:** "Rovelli Vidotto white hole remnants dark matter primordial black holes number density Planck mass evaporated".
