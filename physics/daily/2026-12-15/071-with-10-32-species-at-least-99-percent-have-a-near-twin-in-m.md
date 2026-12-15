# With 10^32 species, at least 99 percent have a near twin in mass that stays in quantum step with them for ten seconds, whatever the mass spectrum

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human
- Lean: [071-with-10-32-species-at-least-99-percent-have-a-near-twin-in-m.lean](071-with-10-32-species-at-least-99-percent-have-a-near-twin-in-m.lean)

## Result
Let every gravitationally coupled species have any mass between 0 and the quantum gravity cutoff. No symmetry, pattern or probability distribution is assumed for the masses.

Call j a twin of i if j is a different species and an equal superposition of i and j, at rest, keeps a survival probability of at least 90 percent at every moment of the first ten seconds. The survival probability is |(e^{-i m_i t} + e^{-i m_j t})/2|^2.

**Claim: for every such mass spectrum, at most 1 species in 100 lacks a twin.**

In the proof, the twins have masses that agree to within 4e-26 GeV, which is 4e-17 eV. For comparison, the two neutral kaon mass states differ by about 3.5e-6 eV, roughly a hundred billion times more. Near-degeneracy on this scale usually calls for a symmetry. Here it is forced by crowding alone.

Two modelling choices are built into the statement:
- The species counted are no heavier than the cutoff, as is usual in the species bound.
- The evolution is free evolution at rest, with decay and interactions ignored. If a selection rule forbids superposing two particular species, read the statement as one about the relative phase of their rest-frame clocks.

## How it follows from the hypothesis
1. **The cutoff is low.** The species bound with N ≥ 10^31 gives Λ ≤ 3900 GeV (`cutoff_le`).
2. **Few mass bins are available.** Divide the range from 0 to Λ into bins of width 4e-26 GeV. Fewer than 10^29 bins are needed.
3. **Sharing a bin means nearly equal mass.** Two masses in the same bin differ by at most 4e-26 GeV (`close_of_floor`).
4. **The survival probability has a closed form.** It equals (1 + cos((m_i - m_j) t))/2 (`survival_eq`).
5. **Nearly equal masses stay in step.** Over ten seconds, about 1.52e25 GeV^-1, the relative phase is at most 0.61 radians. Since cos x ≥ 1 - x^2/2, the survival probability stays above 0.9 (`close_survival`).
6. **Species without a twin occupy separate bins.** By steps 3 and 5, two of them can never share a bin, so there are at most 10^29 (`card_le_of_inj`).
7. **They are a small minority.** Since N ≥ 10^31, at most 1 species in 100 lacks a twin (`main`).

The hypothesis enters twice. Many species lower the ceiling on the masses, and the same many species must then fit under it. The average spacing therefore falls as M_P / N^(3/2), faster than 1/N.

## Why the hypothesis is needed
The result fails for every world with N ≤ 10^29 (`reverse_bound`). In that case Λ ≥ 38000 GeV, and the species can be spaced evenly with gaps Λ/N of at least 3.8e-25 GeV. Any two of them then reach exactly opposite phase within ten seconds, where the survival probability is 0, so no species has a twin.

Equivalently, the result by itself implies that more than 10^29 species exist. This converse is weaker than the hypothesis, because it does not recover the full range of N. The theorem `needs` uses the world with exactly 10^29 species, so even that many is not enough.

```lean
/-- Ten seconds in GeV^-1, using hbar = 6.58e-25 GeV s. -/
def tenSeconds : ℝ := 152 * 10 ^ 23

/-- Survival probability at time `t` of an equal superposition of two states at rest
with masses `a` and `b`. This is the squared modulus of
`(exp (-i a t) + exp (-i b t)) / 2`, written as real part squared plus
imaginary part squared. -/
def survival (a b t : ℝ) : ℝ :=
  ((Real.cos (a * t) + Real.cos (b * t)) / 2) ^ 2 +
    ((Real.sin (a * t) + Real.sin (b * t)) / 2) ^ 2

/-- An arbitrary assignment of masses to the species, all between 0 and the cutoff. -/
def IsSpectrum (w : World) (m : Fin w.numSpecies → ℝ) : Prop :=
  ∀ i, 0 ≤ m i ∧ m i ≤ w.cutoff

/-- Species `i` has a different species `j` as a twin: their equal superposition keeps
survival probability at least 90 percent throughout the first ten seconds. -/
def HasTwin (w : World) (m : Fin w.numSpecies → ℝ) (i : Fin w.numSpecies) : Prop :=
  ∃ j : Fin w.numSpecies, j ≠ i ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ tenSeconds → 9 / 10 ≤ survival (m i) (m j) t

/-- For every mass spectrum below the cutoff, at most 1 species in 100 has no twin. -/
def Result (w : World) : Prop :=
  ∀ m : Fin w.numSpecies → ℝ, IsSpectrum w m →
    100 * (Nat.card {i : Fin w.numSpecies // ¬ HasTwin w m i} : ℝ) ≤ (w.numSpecies : ℝ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match**
- `Result` quantifies over every mass assignment in [0, cutoff]. It bounds the twinless species by N/100, with a twin defined as j ≠ i and survival ≥ 0.9 for all t in [0, 10 s]. The English body says the same.
- "Near twin in mass" is not written in the Lean, but it follows. Survival ≥ 0.9 throughout the window forces |Δm|·t ≤ 0.6435 at t = 10 s, so |Δm| ≤ about 4.2e-26 GeV.
- The constants check out:
  - Ten seconds is 1.52e25 GeV^-1.
  - Λ ≤ 3858 GeV at N = 10^31, which gives about 9.6e28 bins, below 10^29.
  - The phase is at most 0.608 rad, giving survival of about 0.91.
  - The kaon ratio is about 9e10.
- Caveats on the headline:
  - "Whatever the mass spectrum" means any spectrum at or below the cutoff. The headline omits this, but the body states it.
  - "Stays in quantum step" means free evolution at rest, with no decay or interactions. This is also disclosed, and it should stay attached to any short version.
  - "10^32" stands for the range 10^31 to 10^33.

**From the wild part**
- The result is false in the model for every N ≤ 10^29, so neither the modelling assumptions nor pure mathematics gives it. Ordinary particle content (N of order 100) fails.
- The large N is used twice. It lowers the cutoff through the species bound, and it supplies the crowding.
- Both uses are needed. With 10^31 species but masses allowed up to 1.22e19 GeV, there would be about 3e44 bins, and the pigeonhole argument would fail.
- The strongest objection is that this is only a pigeonhole argument plus the species bound. The mathematics is elementary, but the hypothesis is not decorative. The conclusion concerns mass spacing and coherence, so it does not restate the species count.
- The result needs only N above roughly 10^29 to 10^31, not 10^32 specifically. The submission admits that the converse is weaker.
- The 10 s, 90% and 99% thresholds are chosen to fit the available margin. They are not natural physical scales.

**Novelty**
- I ran four searches. They covered Dvali–Redi with near-degeneracy and pigeonhole spacing, Λ/N or M_P/N^(3/2) splitting with coherence time, neutron oscillation among 10^32 copies, and accidental degeneracy from crowding under the species bound.
- I read search summaries and one abstract-level page, not full papers. NOT FOUND therefore means no hit in this search, not proof of absence.
- Closest work found:
  - https://arxiv.org/abs/0905.1709 (Dvali and Redi, "Phenomenology of 10^32 Dark Sectors"): the neutron oscillates into dark copies. The copies are related by an exact permutation symmetry, so any degeneracy is imposed, not forced by counting.
  - https://arxiv.org/abs/2008.06505 (Davoudiasl, Denton and McGady): many quasi-degenerate fermion species, with a gravity limit of N ≲ 10^32. From the summary, the quasi-degeneracy appears to be assumed, not derived. This is the paper to read in full before claiming novelty.
  - https://arxiv.org/abs/0712.3170: relates the number of species to their masses through black hole consistency.
  - https://arxiv.org/pdf/2406.17851v3: species thermodynamics constraining mass spectra and degeneracies.
  - https://arxiv.org/pdf/0710.4344: the source of the species bound.
  - https://arxiv.org/pdf/2312.13278: neutron oscillations into hidden dimensions.
- None of these, as far as I could see, states that an arbitrary sub-cutoff spectrum must contain near-degenerate twins for at least 99% of species, or gives a coherence time for them.

**Verdict:** worth keeping, as a simple but real consequence of the hypothesis. Keep the "masses below the cutoff" and "free evolution at rest" qualifiers with the headline.
