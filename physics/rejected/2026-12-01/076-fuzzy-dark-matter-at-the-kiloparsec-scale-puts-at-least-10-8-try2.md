# Fuzzy dark matter at the kiloparsec scale puts at least 10^89 quanta in each de Broglie volume of the solar neighbourhood

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-at-the-kiloparsec-scale-puts-at-least-10-8-try2.lean](076-fuzzy-dark-matter-at-the-kiloparsec-scale-puts-at-least-10-8-try2.lean)

## Result
Take the measured local dark-matter density near the Sun, 0.3 GeV/cm³, which is 3 × 10^14 eV per m³. Multiply the number density of this species by the cube of its de Broglie wavelength. This gives the mean number of particles sharing one de Broglie cell, which is the occupation number of the wave. Under the hypothesis, this number is at least 10^89. With that many quanta per cell, the dark matter acts as a classical field rather than a gas of separate particles, in the same way a laser beam acts as a wave. This is why a "galaxy-sized quantum wave" can sensibly be treated as a wave.

## How it follows from the hypothesis
1. Because `fraction = 1`, this species carries the whole local density. Its number density is therefore n = 3 × 10^14 / m per m³, with m in eV (`key`).
2. Because `m ≤ 1e-20` eV, n ≥ 3 × 10^34 per m³. This is lemma `hd`, proved by clearing the positive denominator.
3. Because `deBroglie ≥ kpc/10`, cubing this inequality between nonnegative numbers gives λ³ ≥ (kpc/10)³ ≈ 2.94 × 10^55 m³ (`h3`).
4. Both factors are nonnegative, so the two lower bounds multiply (`hprod`): n λ³ ≥ 3 × 10^34 · (kpc/10)³ ≈ 8.8 × 10^89 ≥ 10^89 (`hnum`).

The large number needs two parts of the hypothesis together. The particle is extremely light, so there are very many of them. The wavelength is very long, so each cell is huge. The bound also needs the claim that this one species makes up all of the dark matter, because the fixed physical density is what sets the scale.

## Why the hypothesis is needed
Suppose the species is a negligible share of dark matter (fraction 0). Then its occupation number is 0 and the Result fails (`needs`). If the upper mass bound or the lower wavelength bound is dropped, the occupation number can be made as small as you like: a heavier particle shrinks n, and a shorter wavelength shrinks λ³.

```lean
/-- Local dark-matter density near the Sun: 0.3 GeV/cm³ = 3e14 eV per m³. -/
def rhoLocalEV : ℝ := 3e14

/-- Mean number of particles of this species in one de Broglie volume λ³
    at the local dark-matter density (the occupation number of the wave). -/
def occupation (w : World) : ℝ :=
  w.fraction * rhoLocalEV / w.massEV * deBroglie w ^ 3

/-- The local dark-matter wave has at least 1e89 quanta per de Broglie cell:
    it is a classical field, not a dilute gas of particles. -/
def Result (w : World) : Prop :=
  (1e89 : ℝ) ≤ occupation w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline ("at least 10^89 quanta per de Broglie volume at the local density") states exactly what `Result` says: `1e89 ≤ fraction·ρ_local/m · λ³`. The prose goes further than `Result` in two places. First, the "classical field rather than a gas, like a laser" reading is not formalized. That reading needs Bose statistics, and the proof never uses `Even twiceSpin`, so the bound "holds" for a fermion too, where it means nothing physically because Pauli exclusion would forbid it. Second, `deBroglie` uses a free `vHalo` that is never tied to local solar-neighbourhood kinematics, while ρ is the local value. The model mixes a generic-halo wavelength with a local density. I count the headline as a match and the interpretation as unproved.
- **FROM_WILD: NO.** The proof is arithmetic on three numbers the hypothesis supplies: m ≤ 1e-20 eV, λ ≥ 0.1 kpc and fraction = 1, multiplied by a constant ρ the modeller chose. The output is ρ/m_max · (λ_min)³ ≈ 8.8×10^89. This only puts the hypothesis's own numerical bounds into the definition of occupation number. It is an instantiated use, not a consequence of the physical content. The physically wild parts are bosonic statistics, wave dynamics and soliton cores, and none of them is used. The 10^89 threshold was picked to sit just under the product of the bounds. The "Why the hypothesis is needed" counterexamples show only that the inputs matter, which is true of any product formula.
- **NOVELTY: KNOWN.** Huge occupation numbers for ultralight dark matter, roughly 10^6·(1 eV/m)^4 for the Milky Way, are a textbook result. They are the standard reason ultralight DM is treated as a classical field. Hui et al. 2017 (arXiv:1610.08297) and later reviews give it explicitly. This is a recomputation with looser bounds. Search: "Hui Ostriker Tremaine Witten occupation number de Broglie volume ultralight dark matter classical field". One review in the results also says large occupation alone is not enough for classicality; the density matrix must be sufficiently classical too. That weakens the English interpretation further.
- **Verdict:** not worth keeping. It's a known back-of-envelope estimate that recycles the hypothesis's numbers, and it doesn't use the bosonic part that the classical-field claim depends on.

Sources:
- [Ultra-Light Dark Matter review (arXiv:2005.03254)](https://arxiv.org/pdf/2005.03254)
- [TASI lectures on dark matter models and direct detection (arXiv:1904.07915)](https://arxiv.org/pdf/1904.07915)
- [Probing ultralight and degenerate dark matter with galactic dynamics (arXiv:2312.04978)](https://arxiv.org/pdf/2312.04978)
- [PhysRevD.111.015028 (uchicago.edu)](https://knowledge.uchicago.edu/record/14459/files/PhysRevD.111.015028.pdf)
- [Lecture notes: ultralight axion-like particles (arXiv:2602.17571)](https://arxiv.org/pdf/2602.17571)
- [arXiv:2408.04696](https://export.arxiv.org/pdf/2408.04696)
- [arXiv:2411.14128](https://arxiv.org/pdf/2411.14128)
- [arXiv:2512.18186](https://arxiv.org/pdf/2512.18186)
- [arXiv:2309.15446](https://arxiv.org/pdf/2309.15446)
- [arXiv:2010.01925](https://arxiv.org/pdf/2010.01925)
