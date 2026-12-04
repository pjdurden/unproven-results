# About 1e32 species below the gravity cutoff force two of them to have masses within 1e-15 eV

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [071-about-1e32-species-below-the-gravity-cutoff-force-two-of-the-try2.lean](071-about-1e32-species-below-the-gravity-cutoff-force-two-of-the-try2.lean)

## Result
Suppose about 1e32 species couple to gravity, and each has a mass between 0 and the quantum-gravity cutoff Λ. Then at least two different species have masses that differ by less than 1e-24 GeV, which is 1e-15 eV. This holds for every possible way of assigning the masses. The large species count does more than lower the cutoff. It also forces the spectrum to contain near-exact copies: two species must agree in mass to better than one part in 1e26 of the cutoff. This is the kind of degenerate "hidden copies" spectrum the scenario needs, and here it follows from counting alone.

## How it follows from the hypothesis
1. **The cutoff is bounded (`cutoff_lt`).** The species bound gives Λ²N = (1.22e19)². With N ≥ 1e31 this gives Λ²·1e31 ≤ 1.4884e38, so Λ² < 4000². Since Λ > 0, Λ < 4000 GeV.
2. **Each mass gets a bin.** Map each species i to the bin index ⌊m_i · 1e24⌋. Since 0 ≤ m_i ≤ Λ < 4000, every index is below 4e27. This gives a map from Fin N to Fin (4e27).
3. **Pigeonhole.** The hypothesis gives N ≥ 1e31 > 4e27, so there are more species than bins. `Fintype.exists_ne_map_eq_of_card_lt` then gives two distinct species i ≠ j in the same bin.
4. **Same bin means close masses.** Let F be the shared floor value. Then F ≤ m_i·1e24 < F+1 and F ≤ m_j·1e24 < F+1. So |m_i − m_j|·1e24 < 1, which means |m_i − m_j| < 1e-24 GeV.

## Why the hypothesis is needed
The argument depends on the species count being huge compared with the number of mass bins of width 1e-24 GeV that fit below the cutoff. With few species the result fails. In the world with N = 1 (cutoff 1.22e19 GeV) there is only one species, so no pair of distinct species exists, and the statement is false (`needs`). Without the wild claim, nothing forces species masses to be close together.

```lean
/-- For every assignment of masses (in GeV) to the gravitationally coupled species,
with each mass between 0 and the quantum-gravity cutoff, two distinct species
have masses differing by less than 1e-24 GeV (that is, 1e-15 eV). -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff) →
    ∃ i j, i ≠ j ∧ |m i - m j| < 1 / 10 ^ 24
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The first sentence of the English matches `Result`: for every assignment of masses in [0, Λ], two distinct species have masses within 1e-24 GeV. The English then claims more than that. It says this is "the kind of degenerate 'hidden copies' spectrum the scenario needs" and that the large species count "forces the spectrum to contain near-exact copies." `Result` only says that some pair is close. It says nothing about copies, a full degenerate spectrum or what the scenario requires. The masses are arbitrary functions with no physics attached, so calling the result a feature of the Dvali–Redi scenario is decorative. Because the English adds this interpretation, I answer NO.
- **From the wild claim.** The proof is the pigeonhole principle: more than 4e27 real numbers in [0, 4000) must include two within 1e-24 of each other. That is standard mathematics. The hypothesis does only one job. Through the species bound it supplies "N is large and Λ is bounded," which is a numerical instance of the pigeonhole condition. Any N above about 4e27 would work, so the specific 1e32 and the physics of gravity being "shared" play no part. The `needs` example (N = 1) only shows that pigeonhole needs at least two items. That is a trivial use of the hypothesis as a source of a number, so the answer is NO.
- **Physics.** The result is physically empty. A spacing of 1e-24 GeV is just Λ/N times a bin-count factor, the generic density of N points in an interval. Dvali–Redi already assume N degenerate or nearly degenerate copies (for example N copies of the Standard Model, or KK towers). So near-degeneracy is an input of that literature, not a consequence derived here.
- **Novelty.** I ran one search. The bound Λ = M_P/√N and its link to the TeV scale and to species masses are standard, and Dvali explicitly considers "degenerated-in-mass" species. No source states the pigeonhole corollary, but it is a trivial combination of known facts. I rate it KNOWN.
- **Sources:** [arXiv:0710.4344](https://web3.arxiv.org/abs/0710.4344), [arXiv:0806.3801](https://arxiv.org/pdf/0806.3801), [arXiv:0905.1709](https://ar5iv.arxiv.org/html/0905.1709)
- **Verdict:** discard.
