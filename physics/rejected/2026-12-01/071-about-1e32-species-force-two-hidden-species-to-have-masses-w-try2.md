# About 1e32 species force two hidden species to have masses within 4e-19 eV of each other

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [071-about-1e32-species-force-two-hidden-species-to-have-masses-w-try2.lean](071-about-1e32-species-force-two-hidden-species-to-have-masses-w-try2.lean)

## Result
Suppose the species bound holds and N is at least 1e31. Take any assignment of masses to the N species where every mass lies between 0 and the gravity cutoff Λ. (In Dvali's bound, these are the species that count.) Then two distinct species have masses that differ by less than 4e-28 GeV, which is 4e-19 eV.

So the hidden sectors cannot have generic, widely spread masses. Some pair must be degenerate to within about 1e-19 eV. That is roughly sixteen orders of magnitude finer than the meV-scale neutrino mass splittings.

## How it follows from the hypothesis
1. **Cutoff ceiling.** The species bound gives Λ² N = (1.22e19)² ≈ 1.4884e38. If Λ ≥ 3900, then Λ² ≥ 1.521e7. With N ≥ 1e31 that gives Λ² N ≥ 1.521e38, which is a contradiction. So Λ < 3900 GeV (`cutoff_lt`).
2. **Binning.** Set δ = 4e-28 GeV. Send each species to the bin ⌊m/δ⌋. Every mass lies in [0, Λ], so every bin index is at most ⌊Λ/δ⌋. That leaves at most K = ⌊Λ/δ⌋ + 1 bins.
3. **Counting.** Λ/δ < 3900/δ = 9.75e30, so K < 9.75e30 + 1 < 1e31 ≤ N. There are more species than bins.
4. **Pigeonhole.** Two distinct species i ≠ j land in the same bin (`Finset.exists_ne_map_eq_of_card_lt_of_maps_to`).
5. **Same bin means close masses.** If ⌊a/δ⌋ = ⌊b/δ⌋ and a, b ≥ 0, then |a/δ − b/δ| < 1, so |a − b| < δ (`close_of_floor_eq`).

## Why the hypothesis is needed
The argument depends on the huge lower bound on N. That bound does two jobs: it pushes Λ down to TeV and it supplies more species than there are bins of width 4e-19 eV. With few species the result fails. In the world with N = 1, the cutoff is the Planck mass, and there is no pair of distinct species at all. So the conclusion "some two species are nearly degenerate" is false there (`needs`).

```lean
/-- Mass resolution 4e-28 GeV (that is, 4e-19 eV). -/
def massGap : ℝ := 4 / 10 ^ 28

/-- Whenever all species have masses in `[0, Λ]` (the species counted by the
species bound), two distinct species have masses closer than `massGap`. -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff) →
    ∃ i j, i ≠ j ∧ |m i - m j| < massGap
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what `Result` says and no more. It assumes the hypothesis (N ≥ 1e31) and the species bound, and requires all masses to lie in [0, Λ]. The gap is 4e-28 GeV, which is 4e-19 eV. The "about 1e-19 eV" and "sixteen orders below meV" lines are just rewordings of that number, not new claims. Calling the species "hidden" is decoration and doesn't change the claim.
- **FROM_WILD: NO.** Every interesting step is pigeonhole. Put N points in an interval of length L and some pair is closer than about L/(N−1). The wild hypothesis supplies only one number, N ≈ 1e31–1e33. The species bound is a modelling assumption, and all it does here is turn that number into Λ ≈ M_P/√N ≈ TeV. After that the result is plain arithmetic: Λ/N ≈ 1e3/1e31 GeV ≈ 1e-28 GeV. That is using the hypothesis as a number to plug in, which is exactly what the rejection rule names. Four more problems:
  1. **The physics is empty.** Dvali–Redi's 1e32 species are typically copies of the Standard Model, and in 0710.4344 the species all sit at about the same mass, Λ. Exact degeneracy is the expected case, so "some pair degenerate to 1e-19 eV" constrains nothing anyone believes.
  2. **The mass window is assumed.** The premise that all masses lie in [0, Λ] is added by the Result, not derived. Species heavier than Λ would escape the conclusion entirely.
  3. **"Species" here are just labels.** Splittings far below any physical resolution have no meaning for species that do not interact with one another. The bins are 4e-19 eV wide while the window is about a TeV.
  4. **The `needs` check is weak.** It uses N = 1, where the conclusion fails only because there are no pairs at all. That says nothing about whether the wild content does any work.
- **NOVELTY: KNOWN.** The pigeonhole step itself isn't written out anywhere I found. The underlying "spacing ≈ width/N" estimate is known, though. arXiv:2502.09538 states that N species filling an interval of width ~Λ_H² have spacing ~Λ_H²/N, in a different setting (squared masses, Higgs sector). And Dvali's species-bound papers already fix Λ ≈ M_P/√N with species masses at or below Λ. The Result is the textbook pigeonhole bound applied to those numbers. Search used: "Dvali 10^32 species mass spacing degenerate species pigeonhole Λ/N mass splitting".
- **Verdict.** Don't keep it. It is a correct pigeonhole bound with no physical content, and the hypothesis is used only to supply a number.

Sources:
- [arXiv:0706.2050](https://www.arxiv.org/abs/0706.2050)
- [arXiv:0710.4344](https://pdf.arxiv.org/pdf/0710.4344)
- [arXiv:0806.3801](https://ar5iv.labs.arxiv.org/html/0806.3801)
- [arXiv:2502.09538](https://arxiv.org/html/2502.09538v2)
- [arXiv:2103.15668](https://pdf.arxiv.org/pdf/2103.15668)
