# About 1e32 species force two hidden species to have nearly equal masses, within 1e-18 eV

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [071-about-1e32-species-force-two-hidden-species-to-have-nearly-e-try3.lean](071-about-1e32-species-force-two-hidden-species-to-have-nearly-e-try3.lean)

## Result
Suppose every gravitationally coupled species has a mass between 0 and the gravity cutoff Λ, which it must to count in the species bound. Then for any such assignment of masses, two different species have masses that differ by less than 10⁻²⁷ GeV (10⁻¹⁸ eV). So the hidden sector cannot be spread out. It must contain at least one pair of species whose masses are equal to better than one part in 10³⁰ of the TeV scale.

## How it follows from the hypothesis
1. **The cutoff is low.** The species bound gives Λ²·N = M_P² = (1.22·10¹⁹)² ≈ 1.49·10³⁸ GeV². The hypothesis gives N ≥ 10³¹. Suppose Λ ≥ 4000 GeV. Then Λ²·N ≥ 1.6·10³⁸, which is a contradiction. So Λ < 4000 GeV (`cutoff_lt`).
2. **Sort the species into mass bins.** Cut the mass range into bins of width δ = 10⁻²⁷ GeV, and put each species in bin ⌊m/δ⌋. Every mass satisfies 0 ≤ m ≤ Λ < 4000, so m/δ < 4·10³⁰. That means every species lands in one of fewer than 4·10³⁰ bins (`hbox`).
3. **There are more species than bins.** The hypothesis gives N ≥ 10³¹ > 4·10³⁰ (`hcard`). By the pigeonhole principle (`Fintype.exists_ne_map_eq_of_card_lt`), two different species i ≠ j share a bin.
4. **Species in the same bin have close masses.** If ⌊m_i/δ⌋ = ⌊m_j/δ⌋ = k, then k ≤ m_i/δ, m_j/δ < k+1. So |m_i − m_j|/δ < 1, which gives |m_i − m_j| < δ.

The two halves of the hypothesis do different jobs. The large N lowers Λ, which shrinks the range the masses can occupy. The same large N then supplies more species than that range can hold apart at spacing δ.

## Why the hypothesis is needed
With N = 1 (the ordinary world, where Λ = M_P), there is only one species, so no pair of distinct species exists and Result fails (`needs`). More generally, if N is small, Λ is large and there are few species. For example, N = 10⁶ species spread evenly up to Λ ≈ 10¹⁶ GeV have gaps of about 10¹⁰ GeV. A near-degeneracy at the 10⁻²⁷ GeV level appears only when N is at least about 10³¹.

```lean
/-- Mass resolution in GeV: 1e-27 GeV = 1e-18 eV. -/
def massSplit : ℝ := 1 / 10 ^ 27

/-- Any assignment of masses in `[0, cutoff]` to the gravitationally coupled
species has two distinct species whose masses differ by less than `massSplit`. -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff) →
    ∃ i j, i ≠ j ∧ |m i - m j| < massSplit
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core sentence in the English matches `Result`: any masses in [0, Λ] give two distinct species within 10⁻²⁷ GeV, which is 10⁻¹⁸ eV and about 10⁻³⁰ of a TeV. The English claims more than that in three places.
  - (a) It says that being lighter than the cutoff is something every species "must" satisfy to count in the bound. In `Result` this is only an antecedent. Nothing in `World` links the masses to the species bound.
  - (b) It says that "a near-degeneracy … appears only when N is at least about 10³¹". That is a converse claim and was never proven. `needs` only shows the result fails at N = 1. The "10⁶ species with gaps of 10¹⁰ GeV" example is not formalized either.
  - (c) The headline "force two hidden species to have nearly equal masses" makes this sound like a fact about the physical spectrum. In fact `m` is any function into an interval. Since I'm told to answer NO when unsure, MATCH is NO.
- **FROM_WILD.** The result is the pigeonhole principle, or more simply the observation that N points in an interval of length L have a pair closer than L/(N−1). The hypothesis is only used to say "N is large". Combined with the modelling assumption Λ = M_P/√N, it gives an average spacing of Λ/N ≈ M_P/N^{3/2} ≈ 10⁻²⁹ GeV. That is below 10⁻²⁷ GeV, so the conclusion follows immediately. The large N does matter (roughly N > 5·10³⁰ is needed), but it enters only as a cardinality. Nothing in the physics of the species proposal is used. The masses are arbitrary reals with no dynamics, symmetry or stability argument. The claim amounts to restating "10³² things fit in a TeV-wide box". It also says nothing physically: if the masses are spaced 10⁻²⁷ GeV apart, no experiment could tell them apart, and nothing physical follows from it. Not worth keeping.
- **NOVELTY.** In Dvali and Redi's own setup the species are 10³² copies of the Standard Model related by an exact permutation symmetry. Those copies are exactly degenerate, which is a much stronger statement than this pigeonhole bound. Dvali's original bound also assumes all N species sit at a common mass Λ. So "the species are nearly degenerate" is already built into the source papers, and the result is a weak, trivial corollary of a known picture.
- **Search:** one search for Dvali's 10³² species, mass spectrum, degenerate copies and mass splitting. I found no paper that states this specific pigeonhole bound. I'm calling it KNOWN because the trivial counting fact is standard and the stronger version, exact degeneracy, is already in the source papers.

Sources:
- [arXiv:0706.2050, Dvali, "Black Holes and Large N Species Solution to the Hierarchy Problem"](https://arxiv.org/pdf/0706.2050)
- [arXiv:0710.4344, Dvali & Redi, "Black Hole Bound on the Number of Species"](https://ar5iv.labs.arxiv.org/html/0710.4344)
- [arXiv:0905.1709, "Phenomenology of 10^32 Dark Sectors"](https://ar5iv.arxiv.org/html/0905.1709)
- [arXiv:0912.3167, "Evaporation of Microscopic Black Holes in String Theory and the Bound on Species"](https://arxiv.org/pdf/0912.3167)
