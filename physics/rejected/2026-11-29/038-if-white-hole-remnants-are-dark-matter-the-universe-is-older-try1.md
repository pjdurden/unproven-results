# If white-hole remnants are dark matter, the universe is older than 5120π·10^18 Planck times and holds at least ρ_DM/(1000 m_P) evaporated holes per unit volume

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [038-if-white-hole-remnants-are-dark-matter-the-universe-is-older-try1.lean](038-if-white-hole-remnants-are-dark-matter-the-universe-is-older-try1.lean)

## Result

Suppose white-hole remnants make up at least 1% of the dark matter. Then two things follow.

1. **Age bound.** The universe is older than 5120 π · 10^18 t_P. That is the Hawking lifetime of the lightest allowed primordial hole, one of 10^6 Planck masses.
2. **Count bound.** The present number density of holes that have already finished evaporating is at least ρ_DM / (1000 m_P).

The second bound means the dark matter has to be made of an enormous number of separate objects, each of Planck mass or close to it. Neither statement mentions white holes.

## How it follows from the hypothesis

1. **Lifetime floor (`evapTime_ge`).** Every species is macroscopic, so m0/m_P ≥ 10^6. Cubing gives (m0/m_P)^3 ≥ 10^18. So every species takes at least 5120 π · 10^18 t_P to evaporate.
2. **Remnant density bound (`rhoRem_le`).** Look at each term in the remnant density sum. If the term is nonzero, the species has evaporated. The hypothesis then caps the remnant's mass at 10 m_P, so the term is at most 10 m_P times that species' number density. Every other term is zero. Adding up the terms gives ρ_rem ≤ 10 m_P · n_evap, where n_evap is the number density of evaporated species.
3. **Something has evaporated (`main`, part 1).** The hypothesis gives ρ_DM/100 ≤ ρ_rem, and ρ_DM > 0, so ρ_rem > 0. Assume no species has evaporated, meaning none has an evaporation time below the age of the universe. Then every term of ρ_rem is zero, which is a contradiction. So some species has evaporated. By step 1, its evaporation time is at least 5120 π · 10^18 t_P, and it is less than the age of the universe.
4. **Count bound (`main`, part 2).** Combine ρ_DM/100 ≤ ρ_rem with step 2. This gives ρ_DM ≤ 1000 m_P · n_evap.

## Why the hypothesis is needed

Nothing in the `World` structure ties the age of the universe to the Planck time, and nothing makes any hole evaporate. Take the hypothesis's own model world and change only the age of the universe to t_P. Every field is still valid, but no hole has had time to evaporate, so the age bound fails. What forces the age bound is the hypothesis's claim that remnants of *evaporated* holes are a real part of the dark matter.

```lean
open Classical in
/-- Present number density of primordial holes that have already
finished evaporating. -/
def World.evapNumDens (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

/-- The universe is older than the Hawking lifetime of a 10^6 Planck-mass
hole, and the evaporated-hole number density is at least
rho_DM / (1000 m_P). -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  w.rhoDM ≤ 1000 * w.mP * w.evapNumDens
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English claim states the two parts of `Result`: t_Univ > 5120π·10^18 t_P, and ρ_DM ≤ 1000 m_P · n_evap. The remark "neither statement mentions white holes" is accurate. The sentence about "an enormous number of separate objects, each of Planck mass or close to it" is commentary, not part of the claim. The "at least 1%" premise matches `Hypothesis`. I see no overclaim.
- **From the wild part: no.** The result uses none of what makes the hypothesis wild. It never uses the tunnelling, the white-hole nature of the end state, the huge interior volume (`remVol`), the lifetime of at least t_P(m0/m_P)^4, or darkness (`remCross = 0`). It uses only three things:
  - (a) The definition of `rhoRem` counts only evaporated species, so if ρ_rem > 0, something has evaporated.
  - (b) Remnant mass ≤ 10 m_P.
  - (c) The 1% fraction.
- **The age bound** then follows from the modelling assumption `macroscopic` (m0 ≥ 10^6 m_P) plus the Hawking formula given in the World structure. It amounts to "an evaporated hole exists, and evaporation takes at least the lifetime of the lightest allowed hole." The wild hypothesis only supplies "something evaporated," and that comes from how `rhoRem` is defined, not from any white-hole physics. The bound is also physically empty: the real universe is about 8×10^60 t_P old, compared with about 1.6×10^22 t_P here.
- **The count bound** is the identity "number density ≥ mass density ÷ maximum mass per object" applied to the 1% fraction: ρ_DM/100 ≤ ρ_rem ≤ 10 m_P · n. That makes it a near-restatement of "Planck-mass objects make up ≥1% of the dark matter," not a consequence of the white-hole picture. Any Planck-mass relic would give the same bound, for example the Planck-mass relics of MacGibbon (1987) or the Barrow–Copeland–Liddle relics.
- **Novelty: known.** Rovelli and Vidotto do this estimate themselves in their companion essay ([arXiv:1804.04147](https://arxiv.org/abs/1804.04147v2)). They convert the local dark-matter density into about one Planck-scale white hole per 10,000 km³, which is the same ρ/m_P counting. The production-at-reheating and lifetime argument is in [arXiv:1805.03872](https://arxiv.org/abs/1805.03872v2). [arXiv:2101.01949](https://ar5iv.labs.arxiv.org/html/2101.01949) criticises the remnant-density constraints, and [arXiv:2407.09584](https://arxiv.org/html/2407.09584v4) reviews Planck-mass remnants as dark matter. That primordial black holes well below about 10^15 g have already evaporated is textbook primordial-black-hole physics.
- **Verdict:** Not worth keeping. The result is an instantiated, decorative use of the hypothesis that recovers a known back-of-envelope estimate.
- **Search:** one standard search: "Rovelli Vidotto white hole remnants dark matter number density Planck mass primordial black holes evaporated."

Sources:
- https://arxiv.org/abs/1804.04147v2
- https://ar5iv.arxiv.org/html/1804.04147
- https://arxiv.org/abs/1805.03872v2
- https://ar5iv.labs.arxiv.org/html/2101.01949
- https://arxiv.org/html/2407.09584v4
