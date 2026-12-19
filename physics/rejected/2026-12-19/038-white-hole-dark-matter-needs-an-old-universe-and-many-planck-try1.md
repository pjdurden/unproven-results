# White-hole dark matter needs an old universe and many Planck-mass objects

- Hypothesis: #38 White-hole remnants are dark matter ([file](../../hypotheses/038-white-hole-remnants-are-dark-matter.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [038-white-hole-dark-matter-needs-an-old-universe-and-many-planck-try1.lean](038-white-hole-dark-matter-needs-an-old-universe-and-many-planck-try1.lean)

## Result
Suppose the hypothesis holds. Then two things follow:

1. **The universe is old.** Its present age is greater than 5120 π · 10^18 Planck times.
2. **There are many dark objects.** The dark-matter density is at most 1000 Planck masses times the total present number density of all primordial-hole species. Put the other way: the hypothesis fixes a minimum number of dark objects per unit volume, roughly ρ_DM / (1000 m_P).

Neither statement mentions white holes. Both are statements about the age of the universe and about how dark matter is split into objects.

## How it follows from the hypothesis
1. **Each term is capped.** Take any species whose term in `rhoRem` is nonzero. That species has evaporated. The hypothesis then says its remnant mass is at most 10 m_P. So the term is at most `numDens i * (10 mP)`. Terms that are zero satisfy the same bound because number densities are nonnegative. Summing gives `rhoRem ≤ 10 mP · Σ numDens`.
2. **The density bound.** The hypothesis also says `rhoDM / 100 ≤ rhoRem`. Combined with step 1, this gives `rhoDM ≤ 1000 mP · Σ numDens`.
3. **Some species has evaporated.** `rhoDM > 0`, so `rhoRem > 0`. If no species had evaporated, every term of `rhoRem` would vanish. So at least one species has already finished evaporating.
4. **Evaporation is slow.** Every hole is macroscopic, so `m0/mP ≥ 10^6`. The evaporation law then gives `evapTime ≥ 5120 π tP · 10^18`.
5. **The age bound.** The species from step 3 finished evaporating before today. So `tUniv > evapTime ≥ 5120 π tP · 10^18`.

## Why the hypothesis is needed
Without the hypothesis, nothing ties the observed dark matter to primordial holes. Take a world with no hole species at all (`n = 0`) and a positive dark-matter density. There, `Σ numDens = 0`, so `rhoDM ≤ 1000 mP · Σ numDens` fails. The age bound also has nothing to rest on, because no hole has to have evaporated.

The hypothesis supplies the three things the argument uses:
- remnants make up at least 1% of dark matter, which forces some species to have evaporated;
- each remnant has Planck-scale mass, which caps the mass per object;
- holes start macroscopic, which makes evaporation slow.

```lean
def Result (w : World) : Prop :=
  5120 * Real.pi * w.tP * 10 ^ 18 < w.tUniv ∧
  w.rhoDM ≤ 1000 * w.mP * ∑ i ∈ Finset.range w.n, w.numDens i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Both clauses of the English say what Result says: tUniv > 5120π·10^18 tP, and rhoDM ≤ 1000 mP·Σ numDens. The title's "many Planck-mass objects" goes slightly beyond Result. Result bounds a number density and says nothing about the mass of each object. That is minor, so I accept the match.
- **Not from the wild part.** Neither conclusion depends on the speculative content: tunnelling, white holes, huge interiors, long lifetimes, or information storage.
  - **Density bound.** This is bookkeeping. If at least 1% of ρ_DM sits in objects of at most 10 m_P each, there must be at least ρ_DM/(1000 m_P) of them per unit volume. Any Planck-mass remnant of any kind gives the same result: a stable Hawking relic (MacGibbon 1987), a generic Planck relic, or a Planck-star remnant. The "white hole" label does no work. The fate, remLife, remVol and remCross conditions are never used.
  - **Age bound.** This comes from the `macroscopic` modelling assumption (m0 ≥ 10^6 m_P) plus the standard Hawking evaporation law. The hypothesis only adds "remnants are non-negligible, so some hole has already evaporated." The resulting bound is about 10^22 t_P, roughly 10^-21 s, which says almost nothing next to the real age of about 8×10^60 t_P. Holes evaporating today start near 10^19 m_P, so the 10^6 floor is just the modeller's chosen number.
  - **Overall.** This is arithmetic on the mass-cap and fraction parameters. The new idea is used only decoratively.
- **Novelty.** The number-density point is already in the source paper. Rovelli and Vidotto estimate the local dark-matter density as about one Planck-scale white hole per 10,000 km³, which is this same ρ/m_P count. Relic-abundance estimates of this kind are standard in Planck-relic work, e.g. Trivedi & Loeb 2025 and "Closer look at white hole remnants" (2021).
- **Verdict.** Not worth keeping: it's a trivial consequence of the parameters, the result is already known, and the age bound has no physical content.
- **Search:** "Planck mass remnants dark matter number density primordial black holes evaporated Rovelli Vidotto white hole".

Sources:
- [White-hole dark matter and the origin of past low-entropy (arXiv:1804.04147)](https://arxiv.org/abs/1804.04147v3)
- [ar5iv version](https://ar5iv.arxiv.org/html/1804.04147)
- [Closer look at white hole remnants (arXiv:2101.01949)](https://ar5iv.labs.arxiv.org/html/2101.01949)
- [Rovelli 2024 review, arXiv:2407.09584](https://arxiv.org/abs/2407.09584)
- [Could Planck Star Remnants be Dark Matter? (arXiv:2506.03334)](https://export.arxiv.org/pdf/2506.03334)
