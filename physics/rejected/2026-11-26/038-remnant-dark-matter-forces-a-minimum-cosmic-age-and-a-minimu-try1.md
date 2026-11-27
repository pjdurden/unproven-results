# Remnant dark matter forces a minimum cosmic age and a minimum remnant number density

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [038-remnant-dark-matter-forces-a-minimum-cosmic-age-and-a-minimu-try1.lean](038-remnant-dark-matter-forces-a-minimum-cosmic-age-and-a-minimu-try1.lean)

## Result

In any world where the hypothesis holds, two things are true:

1. The universe is older than 5120 π · 10^18 Planck times.
2. The present number density of holes that have already evaporated is at least ρ_DM / (1000 m_P).

The first is a lower bound on cosmic age that comes only from dark matter. The second says the dark sector must be packed with an enormous number of Planck-scale objects: roughly one per 1000 Planck masses of dark matter. Neither bound mentions remnants, lifetimes or volumes.

## How it follows from the hypothesis

1. **Each remnant term is bounded by its evaporated-hole count** (`rhoRem_le`). For every species, the remnant contribution `numDens · remMass` is nonzero only if the species evaporated. Then the hypothesis gives `remMass ≤ 10 m_P`. So the term is at most `10 m_P · numDens`, which is `10 m_P` times that species' term in `nEvap`. Otherwise the remnant term is 0, and the right side is nonnegative. Summing gives `rhoRem ≤ 10 m_P · nEvap`.
2. **Some species has evaporated** (`exists_evap`). Suppose no species with `i < n` evaporated. Then every summand of `rhoRem` is 0, so `rhoRem = 0`. This contradicts `ρ_DM / 100 ≤ rhoRem` with `ρ_DM > 0`.
3. **An evaporated hole needed a long time** (`age_bound`). Every hole is macroscopic, so `10^6 ≤ m0/m_P`. Cubing gives `10^18 ≤ (m0/m_P)^3`. Multiplying by `5120 π t_P > 0` gives `5120 π · 10^18 · t_P ≤ evapTime`.
4. **Age bound.** Combine step 3 with `evapTime i < tUniv` for the species from step 2.
5. **Number-density bound.** Chain `ρ_DM / 100 ≤ rhoRem ≤ 10 m_P · nEvap` and rearrange to `ρ_DM / (1000 m_P) ≤ nEvap`.

## Why the hypothesis is needed

The structure `World` by itself says nothing about what an evaporated hole becomes. It also does not tie the dark-matter density to evaporated holes. A world can have a young universe, `tUniv = t_P`, in which no hole has evaporated. Its dark matter can be entirely `rhoOther`. Then the age bound fails, as `needs` shows. Only the claim that remnants are a non-negligible share of dark matter and weigh at most 10 m_P forces holes to have evaporated, and in large numbers.

```lean
open Classical in
/-- Present number density of primordial holes that have already finished
Hawking evaporation. -/
def World.nEvap (w : World) : ℝ :=
  ∑ i ∈ Finset.range w.n, if w.evaporated i then w.numDens i else 0

/-- The universe is older than 5120 π 10^18 Planck times, and evaporated holes
have present number density at least ρ_DM / (1000 m_P). -/
def Result (w : World) : Prop :=
  5120 * Real.pi * 10 ^ 18 * w.tP < w.tUniv ∧
  w.rhoDM / (1000 * w.mP) ≤ w.nEvap
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result accurately. The first part is a strict lower bound on cosmic age: 5120π·10^18 t_P < tUniv. The second is nEvap ≥ ρ_DM/(1000 m_P). One gloss goes slightly beyond the Lean: the English says the dark sector is "packed with Planck-scale objects". Formally nEvap counts holes that have evaporated, and they only correspond to remnants through the hypothesis. That is interpretation, not an extra claim.
- **FROM_WILD = NO.** The wild physics is never used. The proof does not touch white-hole tunnelling, the t_P(m0/m_P)^4 lifetime, the huge interior volume or the zero cross-section. It uses only three facts:
  1. Remnants are at least 1% of dark matter.
  2. Remnants weigh at most 10 m_P.
  3. Remnants exist only for species that have evaporated.

  Given those, the number-density bound is simple division: at least ρ_DM/100 of mass, at most 10 m_P per object, so at least ρ_DM/(1000 m_P) objects. The constants 100 and 10 are choices made in the encoding, not physics. The age bound comes from "some hole evaporated" plus the modelling assumption `macroscopic` (m0 ≥ 10^6 m_P, an arbitrary cutoff) and the standard Hawking time law. Physically, both bounds say only that if dark matter includes remnants of evaporated holes, some holes have evaporated and the remnants are as numerous as their mass requires. Any Planck-mass relic dark-matter model gives the same result, white holes or not. The result rests on the encoding constants, not on the hypothesis.
- **NOVELTY = KNOWN.** Rovelli and Vidotto do this estimate themselves. In "White-hole dark matter and the origin of past low-entropy" they turn a local dark-matter density of about 0.01 M☉/pc³ into roughly one Planck-scale white hole per 10,000 km³. That is the number-density bound with real numbers in place of the 1000 m_P constant. The scenario also assumes the primordial holes have already evaporated, and it is standard that this caps their formation mass at what evaporates within the age of the universe, which is equivalent to the age bound. The 2024 Rovelli et al. review covers the same Planck-mass remnant dark-matter estimates.
- Search run: "Planck mass white hole remnants dark matter number density one per 10000 cubic kilometers Rovelli Vidotto".
- **Verdict:** not worth keeping. It is trivial arithmetic on the encoding constants plus a modelling cutoff, and the literature already gives it in numerical form.

Sources:
- [White-hole dark matter and the origin of past low-entropy (arXiv:1804.04147)](https://arxiv.org/abs/1804.04147v3)
- [Planck stars, White Holes, Remnants and Planck-mass quasi-particles (arXiv:2407.09584)](https://arxiv.org/abs/2407.09584)
- [Hypothesis source (arXiv:1805.03872)](https://arxiv.org/abs/1805.03872)
