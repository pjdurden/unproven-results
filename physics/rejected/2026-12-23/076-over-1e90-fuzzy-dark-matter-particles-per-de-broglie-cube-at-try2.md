# Over 1e90 fuzzy dark matter particles per de Broglie cube at the solar-neighbourhood density

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [076-over-1e90-fuzzy-dark-matter-particles-per-de-broglie-cube-at-try2.lean](076-over-1e90-fuzzy-dark-matter-particles-per-de-broglie-cube-at-try2.lean)

## Result
Take a mass density of 0.4 GeV/cm³ (4e14 eV per m³), the usual estimate for dark matter near the Sun. Suppose the species makes up a fraction `fraction` of that density. Its number density is then fraction · 4e14 / massEV per m³. Multiply by the cube of the halo de Broglie wavelength to get the expected number of particles in one de Broglie cube.

Here λ = 2πħ/(mv), so λ · (mv) = 2πħ = h. A cube of side λ, paired with a momentum box of side mv, is exactly one quantum phase-space cell of volume h³. The count is therefore the mean occupation number of a phase-space cell. The Result says this number is at least 1e90 in every world where the hypothesis holds.

The Pauli principle caps any fermion species at twiceSpin + 1 particles per cell. An occupation of 1e90 is therefore far outside anything fermionic. The halo has to behave as a classical wave field built from a macroscopic Bose condensate-like state, not as a gas of separate particles. The Lean statement contains only the bound `1e90 ≤ occupation w`. The fermion comparison is the physical reading of that bound.

## How it follows from the hypothesis
1. From the hypothesis take `fraction = 1`, the mass ceiling `massEV ≤ 1e-20`, and the wavelength floor `kpc/10 ≤ deBroglie w`.
2. The lower bound on λ gives (kpc/10)³ ≤ λ³, because cubing is monotone on nonnegative numbers.
3. The mass ceiling gives a number-density floor: 4e14/1e-20 ≤ 4e14/massEV.
4. Multiply the two nonnegative bounds: occupation ≥ 4e34 · (3.0857e18 m)³ ≈ 1.17e90 ≥ 1e90. This final step is plain numerical evaluation.

## Why the hypothesis is needed
The bound comes from the hypothesis's "all of dark matter" clause (fraction = 1) combined with the ultralight mass ceiling. The witness in `needs` has fraction 0, so its occupation is 0. The same thing happens if the mass is changed instead. A 100 GeV particle that makes up all of dark matter, at a halo speed of 1e5 m/s, has occupation around 1e-28, which is far below 1 and squarely in the particle regime. Only the claimed ultralight, all-of-dark-matter species forces the 1e90 figure.

```lean
/-- Local dark-matter energy density 0.4 GeV/cm³, expressed in eV per m³. -/
def rhoLocalEV : ℝ := 4e14

/-- Mean number of particles of this species in one de Broglie cube
    (equivalently, in one phase-space cell h³), at the local density. -/
def occupation (w : World) : ℝ :=
  w.fraction * rhoLocalEV / w.massEV * deBroglie w ^ 3

/-- The phase-space occupation of the halo exceeds 1e90. -/
def Result (w : World) : Prop := (1e90 : ℝ) ≤ occupation w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches Result: the bound `1e90 ≤ occupation w` holds wherever the hypothesis holds, at the fixed local density of 4e14 eV/m³. The Pauli/fermion paragraph is clearly labelled as interpretation, not part of the Lean statement. The arithmetic checks out: 4e14/1e-20 × (3.0857e18 m)³ = 4e34 × 2.94e55 ≈ 1.17e90. One small slip: the English points to a witness called `needs`, but the Lean names it `notAlways`.
- **FROM_WILD ,  NO:** Result is just the hypothesis's own numbers multiplied together. It takes the mass ceiling (1e-20 eV), the wavelength floor (kpc/10) and fraction = 1, then times by a fixed density constant. That is arithmetic on the stated parameter ranges, so it is a restatement, not a new consequence. Specific problems:
  - It never uses the bosonic clause (`Even twiceSpin`). So the "this can't be fermionic" reading is not proved; it is only commentary.
  - The only physics added is the local density, a fixed modelling constant. The "wild" content ,  quantum behaviour at galactic scale ,  is never touched. The wavelength floor is put into the hypothesis by hand, not derived.
  - The counterexamples in "why the hypothesis is needed" (fraction 0, or a 100 GeV particle) only show that changing the inputs changes the output. They don't make the result deep.
  - The 1e90 figure sits at the edge of the allowed parameter box, not at a value forced by the physics. At the canonical 1e-22 eV the occupation is many orders larger.
- **NOVELTY ,  KNOWN:** Huge de Broglie-volume occupation numbers for ultralight dark matter, and the Pauli contrast behind the Tremaine–Gunn bound, are textbook points in this field.
  - Hui's 2021 review ([arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)) gives the occupancy as roughly (34 eV/m)⁴ × (250 km/s / v)³, and concludes that particles well below about 30 eV behave as a classical wave.
  - Hui, Joyce, Landry and Li ([arXiv:2004.01188](https://arxiv.org/pdf/2004.01188v2.pdf)) discuss large occupancy as what makes the field behave classically.
  - The original paper is Hui, Ostriker, Tremaine and Witten ([arXiv:1610.08297](https://arxiv.org/abs/1610.08297), [ar5iv](https://ar5iv.arxiv.org/html/1610.08297)).
  - Search used: "fuzzy dark matter occupation number de Broglie volume enormous Hui Ostriker Tremaine Witten".
- **Verdict:** Not worth keeping. It is a correctly computed restatement of a known fact, with the interesting part (bosons only) left out of the formal statement.
