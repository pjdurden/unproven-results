# If 10^31 or more species all lie below the gravity cutoff, two of them have masses within 10^-18 eV

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [071-if-10-31-or-more-species-all-lie-below-the-gravity-cutoff-tw-try3.lean](071-if-10-31-or-more-species-all-lie-below-the-gravity-cutoff-tw-try3.lean)

## Result

Take any world that satisfies the species bound and has at least 10^31 gravitationally coupled species. Give each species any mass between 0 and the quantum-gravity cutoff Λ. Then two different species have masses that differ by less than 10^-27 GeV, which is 10^-18 eV. This holds for every possible list of masses.

For scale, 10^-18 eV is about fifteen orders of magnitude smaller than the measured neutrino mass splittings. So if the hypothesis holds and every species lies below the cutoff, the hidden spectrum must contain at least one pair that no mass measurement could tell apart.

## How it follows from the hypothesis

1. **The cutoff is at most 3.9 TeV.** The species bound gives Λ²·N = M_P², with M_P = 1.22×10^19 GeV. The hypothesis gives N ≥ 10^31. Together these give Λ²·10^31 ≤ 1.4884×10^38, so Λ² ≤ 1.4884×10^7, which is less than 3900². Lean lemma: `cutoff_le_3900`.
2. **Split the allowed mass range into bins.** Cut [0, Λ] into bins of width δ = 10^-27 GeV, and put a mass m into bin ⌊m/δ⌋. Every mass is at most Λ, so every bin index is at most ⌊Λ/δ⌋ ≤ 3.9×10^30. That leaves at most 3.9×10^30 + 1 bins.
3. **There are more species than bins.** The hypothesis gives N ≥ 10^31, and 10^31 is larger than 3.9×10^30 + 1.
4. **Pigeonhole.** Two different species i ≠ j land in the same bin. This step uses Mathlib's `Fintype.exists_ne_map_eq_of_card_lt`.
5. **Same bin means masses within δ.** If ⌊a⌋ = ⌊b⌋ for nonnegative a and b, then |a − b| < 1. Taking a = m_i/δ and b = m_j/δ gives |m_i − m_j| < δ.

## Why the hypothesis is needed

In the world with one species (`mkWorld 1`), there are no two distinct species, so Result fails. In general, step 3 needs the hypothesis's lower bound on N in two ways: the bound pushes Λ down to the TeV range, which keeps the number of bins small, and it makes the species numerous.

The count is tight. With N = 10^30, the species bound gives Λ ≈ 12 TeV. That allows about 1.2×10^31 bins for only 10^30 species, so the masses can be spaced more than δ apart. The conclusion therefore needs N to be roughly as large as the claimed 10^32, not just large.

```lean
/-- A mass splitting of 1e-27 GeV, that is 1e-18 eV. -/
def massGap : ℝ := 1 / 10 ^ 27

/-- However the `N` species are given masses in `[0, Λ]`, two distinct species
have masses closer than 1e-18 eV. -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff) →
    ∃ i j, i ≠ j ∧ |m i - m j| < massGap
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **MATCH.** The core of the English matches Result. 10^-27 GeV is 10^-18 eV, and the strict "<" agrees with the Lean inequality. But the headline claims more than Hypothesis → Result supports:
  - It says "10^31 or more species". The Hypothesis also caps N at 10^33. The statement still holds for larger N, but that is not what was checked.
  - "No mass measurement could tell apart" is a physical reading that Lean did not prove.
  - The tightness claim about N = 10^30 (Λ ≈ 12 TeV, about 1.2×10^31 bins) has no Lean proof behind it.
  - A hostile reading counts this as overclaiming.
- **FROM_WILD.** The Hypothesis is used in a real numerical way, since the lower bound on N is needed. But Result is just the pigeonhole principle applied to the modelling assumptions:
  - The species bound gives Λ = M_P/√N.
  - Pigeonhole then forces two of the N masses in [0, Λ] to lie within Λ/(N−1) ≈ M_P/N^{3/2} of each other. With N ≈ 10^32 that is about 1e-29 GeV, below the 1e-27 GeV gap.
  - So the content is "a huge number of points in a bounded interval has a close pair". That is elementary maths plus arithmetic, and it says nothing new about the physics of species.
  - The physics also misses the point. In Dvali–Redi's own setup the species are often about 10^32 *copies* of the Standard Model, which are exactly degenerate. A theorem that some pair is closer than 10^-18 eV adds nothing to that picture.
  - "All species lie at or below Λ" is an extra assumption written into Result. Dvali–Redi state it as a consequence of the species bound (species masses ≲ M_P/√N), not as a new prediction.
  - The hypothesis is doing decorative numerical work, so I answer NO.
- **NOVELTY.** One search: "Dvali 10^32 species mass spectrum spacing below TeV cutoff pigeonhole mass splitting". It turned up the species bound and the TeV-cutoff papers. It found no explicit statement of a pigeonhole bound on mass splittings. The result is probably too trivial to have been written down.
- **Verdict:** not worth keeping.

Sources:
- [arXiv:0710.4344](https://web3.arxiv.org/abs/0710.4344)
- [arXiv:0905.1709](https://ar5iv.labs.arxiv.org/html/0905.1709)
- [arXiv:0804.0769](https://ar5iv.labs.arxiv.org/html/0804.0769)
- [arXiv:0806.3801](https://arxiv.org/pdf/0806.3801)
