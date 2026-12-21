# With 10^32 species, at least 99 percent have a near twin in mass that stays in quantum step with them for ten seconds, whatever the mass spectrum

- Hypothesis: #71 10^32 particle species weaken gravity ([file](../../hypotheses/071-10-32-particle-species-weaken-gravity.md), [Lean](../../formal/H071.lean))
- Date: 2026-12-15
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [071-with-10-32-species-at-least-99-percent-have-a-near-twin-in-m.lean](071-with-10-32-species-at-least-99-percent-have-a-near-twin-in-m.lean)
- Paper (preprint): [071-with-10-32-species-at-least-99-percent-have-a-near-twin-in-m.pdf](071-with-10-32-species-at-least-99-percent-have-a-near-twin-in-m.pdf) ([LaTeX source](071-with-10-32-species-at-least-99-percent-have-a-near-twin-in-m.tex)), DOI [10.5281/zenodo.25471718](https://doi.org/10.5281/zenodo.25471718)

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

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I read this by hand and did not compile it.

## Bottom line

The file proves only two things:

1. Some `World` has between 10³¹ and 10³³ species (witness: N = 10³²).
2. Some `World` does not (witness: N = 1).

**`Result` is only defined, never proved.** No theorem says `Hypothesis w → Result w`, `Result w` or `¬ Result w`, and nothing asserts that our universe satisfies `Hypothesis`.

## `World`

A `World` consists of four numbers with constraints:
- `planckMass` is a real equal to exactly 1.22 × 10¹⁹.
- `numSpecies` is a natural number N ≥ 1.
- `cutoff` is a real Λ > 0 with Λ²·N = `planckMass`².
- `bhThreshold` is a real equal to Λ.

Since Λ > 0, these force Λ = 1.22 × 10¹⁹ / √N. A `World` therefore has one free parameter, and there is exactly one for each N ≥ 1. The species bound is an exact equality assumed as a field, not derived. Units exist only in comments.

`bhThreshold` is just another name for Λ. Neither `Hypothesis` nor `Result` uses it, so nothing here says anything about black holes.

## `Hypothesis w`

It says 10³¹ ≤ N ≤ 10³³, with both ends included. It restricts only N. The "near 1 TeV" remark is not stated in Lean, but the fields imply Λ between about 386 GeV and 3,858 GeV.

## `mkWorld`, `sat`, `notAlways`

`mkWorld N hN` builds the unique world with N species, given a proof that N > 0. The two theorems show that `Hypothesis` is neither contradictory nor automatic. They give no evidence that it is true, and neither mentions `Result`.

## `tenSeconds` and `survival`

`tenSeconds` is the real number T = 1.52 × 10²⁵. With the stated ħ, that is about 10.002 seconds.

`survival a b t` is defined for all real a, b and t, including negative ones. It simplifies to

(1 + cos((a − b)t)) / 2 = cos²((a − b)t / 2).

It depends only on the mass difference and time. It is 1 when t = 0 or a = b. It measures only dephasing between two states at rest: no decay, interaction, momentum or gravity is modelled.

## `IsSpectrum w m`

Every species i has 0 ≤ m(i) ≤ Λ.
- Both endpoints are allowed, so "below the cutoff" really means "at or below".
- Masses may repeat, and all may be equal or zero.
- No ordering, distribution or physical plausibility is required.

## `HasTwin w m i`

There is at least one species j ≠ i such that, for **every** real t with 0 ≤ t ≤ T, survival is at least 9/10.

This is equivalent to some other species having a mass within

ε = arccos(0.8) / T ≈ 4.23 × 10⁻²⁶ GeV (inclusive).

- Later revivals of the oscillation cannot rescue a larger gap, because the bound must hold throughout the interval.
- j must be a different index, not a different mass. Equal-mass species are perfect twins.
- One j must work for all t.
- Being twins is symmetric but not transitive, and many species can share the same twin. This is not a pairing.

## `Result w`

For **every** mass assignment m with all masses in [0, Λ], 100 × (number of species with no twin) ≤ N.

- This is a worst-case statement over all spectra, not one about typical or actual spectra.
- The bound is non-strict: exactly 1% twinless is allowed.
- For N < 100, it requires that no species is ever twinless.
- For N = 1, it is false: the only species has no possible twin, and 100 ≤ 1 fails.

**When it is true (my calculation, not in the file):** twinless species must be more than ε apart, so there are fewer than Λ/ε + 1 of them. An adversarial spectrum essentially attains this limit when N is large enough. `Result` therefore depends only on N, and holds roughly when N ≥ 9.4 × 10³⁰:

| N | Maximum twinless (approx.) | Allowed (N/100) | `Result` |
|---|---|---|---|
| 1 | 1 | 0.01 | false |
| 10³¹ | 9.1 × 10²⁸ | 10²⁹ | true, narrowly |
| 10³² | 2.9 × 10²⁸ | 10³⁰ | true |
| 10³³ | 9.1 × 10²⁷ | 10³¹ | true |

So `∀ w, Hypothesis w → Result w` is mathematically true, but the file neither states nor proves it. It is a pigeonhole fact: too many masses in too short an interval. Only the lower bound on N matters; the upper bound 10³³ is unnecessary.

## Junk values and degenerate cases

- **Division by zero:** never occurs. The only variable denominator is √N, and N > 0. The others are the literals 2 and 10, in real division.
- **Square root of a negative:** never occurs, since N ≥ 0.
- **Natural subtraction:** none is used.
- **Empty type:** `Fin 0` is excluded by N > 0. Without that field, N = 0 would make `Result` trivially true (0 ≤ 0), though the species bound would also rule it out.
- **`Nat.card` of an infinite type is 0:** not triggered, because the subtype of `Fin N` is finite. The count is genuine.
- **Vacuity:** `Result` is never vacuous over spectra, since the all-zero spectrum always qualifies. The time interval is also nonempty.
- **Default values:** none are used.

## Compilation caveat

As pasted, there are no imports. `mkWorld` and `survival` also use noncomputable real operations, so they need `noncomputable` or an enclosing `noncomputable section`. Without one, Lean should reject those definitions. This does not affect their mathematical meaning.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Verdict:** Worth keeping, as a modest but real consequence. The mathematics is elementary pigeonhole. The physical content is that crowding alone forces near-degeneracy, with no symmetry assumed.

**MATCH**
- `Result` quantifies over every mass assignment in [0, Λ] and bounds the twinless species by N/100. That is "at least 99 percent have a twin, whatever the spectrum".
- "In quantum step for ten seconds" is defined in the text as survival of at least 0.9 at every moment of 0 ≤ t ≤ 10 s, which is what `HasTwin` says. `tenSeconds` is about 10.002 s.
- The headline leaves out three things that the body states:
  - Masses are capped at the cutoff.
  - "In step" means at least 90 percent survival.
  - The evolution is free and at rest, with no decay or interactions.
- The headline should say "any mass spectrum below the cutoff". "Twin" also does not mean a one-to-one pairing, since many species can share the same twin.
- The blind reader's complaint that `Result` is never proved concerns only the excerpt they saw. You state that Lean has checked Hypothesis → Result. Their reading of what `Result` means agrees with the English.
- The quoted numbers hold up:
  - Λ ≤ 3858 GeV at N = 10^31.
  - About 9.6e28 bins of width 4e-26 GeV, which is below 10^29.
  - Phase at most 0.608 rad, so survival is at least about 0.907.
  - The kaon splitting is about 9e10 times larger.

**FROM_WILD**
- The modelling assumptions alone do not give the result. It fails for every world with N ≤ 10^29, and the blind reader puts the true threshold near 9.4e30. The hypothesis floor of 10^31 is therefore close to what is needed.
- N does two jobs: it lowers the mass ceiling through the species bound, and it supplies the crowd that must fit under it. With the ceiling left at M_P, 10^31 species could be spaced about 1.2e-12 GeV apart, so no twins would be forced.
- It is not a restatement or special case, because the conclusion concerns mass gaps and phase coherence, neither of which appears in the hypothesis.
- Strongest objections, none fatal:
  - Only the lower bound on N is used. The 10^33 upper bound is idle.
  - The 10 s, 90 percent and 99 percent figures are chosen to fit the 10^31 floor, so they are not natural scales.
  - Physical reach is limited. Most species may be unstable or unable to be superposed with one another, so this is a statement about mass gaps, not a predicted oscillation signal.
  - In the exact-copies version of the scenario, twins are trivial because the copies are degenerate by symmetry. The result adds something only for generic spectra.

**NOVELTY**

I searched for near-degeneracy from crowding, Λ/N or M_P/N^(3/2) mass spacing, pigeonhole arguments, and coherence or oscillation among 10^32 species. I found no statement of this result. "Not found" reflects a limited search, not proof of novelty. Closest work:
- https://arxiv.org/abs/0710.4344 (Dvali–Redi): I read only the abstract page. It caps each species' mass near M_P/√N, which is the ceiling used here, and says nothing about splittings.
- https://arxiv.org/abs/0706.2050 (Dvali): the source of the species bound. It appeared in search results, and I did not read the full text.
- https://arxiv.org/abs/0905.1709 ("Phenomenology of 10^32 Dark Sectors"): the nearest in topic. It treats neutron oscillation into dark copies, but its degeneracy comes from an assumed exact permutation symmetry and its splittings from operator coefficients, not from crowding. The last part of the text was not read.
- https://arxiv.org/abs/2008.06505 (Davoudiasl–Denton, ultralight fermionic dark matter): considers many quasi-degenerate species and notes a possible limit of N ≲ 10^32. From search summaries, the near-degeneracy looks assumed, not derived. The PDF did not extract, so I could not check the full text. **Check this one by hand before claiming novelty.**
- https://arxiv.org/abs/2102.01111 (swampland lectures): uses N = Λ_QG/Δm for towers of states. This is the same counting relation, but for regular towers. It is not a worst-case statement over arbitrary spectra and has no coherence claim.

The average spacing Λ/N is a one-line estimate that an expert would find obvious. Any claim of novelty should rest on the worst-case 99 percent statement and the failure below 10^29, not on the spacing formula.
