# Fuzzy dark matter puts more than 1e89 quanta in each de Broglie cell of the local halo

- Hypothesis: #76 Dark matter is a galaxy-sized quantum wave ([file](../../hypotheses/076-dark-matter-is-a-galaxy-sized-quantum-wave.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [076-fuzzy-dark-matter-puts-more-than-1e89-quanta-in-each-de-brog-try2.lean](076-fuzzy-dark-matter-puts-more-than-1e89-quanta-in-each-de-brog-try2.lean)

## Result
Take the standard local dark-matter density of 0.3 GeV/cm³, which is 3e14 eV/m³. If the species makes up all of the dark matter, then the mean number of its quanta inside one de Broglie volume λ³ is at least 1e89.

This number is the phase-space occupancy. When it is that large, the dark matter acts as a classical field, the way laser light does, rather than as a gas of separate particles. That is the regime the wave picture of galactic dark matter needs. It also explains why the species has to be a boson: the Pauli principle limits a fermion of spin s to 2s+1 quanta per cell.

## How it follows from the hypothesis
1. The hypothesis gives `fraction = 1`, so the species has the full local density ρ = 3e14 eV/m³.
2. The hypothesis gives an upper bound on the mass, m ≤ 1e-20 eV. So the number density is n = ρ/m ≥ 3e14 / 1e-20 = 3e34 per m³.
3. The hypothesis gives a lower bound on the wavelength, λ ≥ kpc/10 ≈ 3.0857e18 m. Cubing is monotone on nonnegative numbers, so λ³ ≥ (kpc/10)³ ≥ 2.9e55 m³.
4. Multiplying the two bounds gives n λ³ ≥ 3e34 × 2.9e55 = 8.7e89 ≥ 1e89.

The result needs three parts of the claim together: all of dark matter is this species, the mass is ultralight, and the wavelength is kiloparsec-sized. The mass enters twice, once through the number density and once through the size of the wavelength cell.

## Why the hypothesis is needed
Take a species that makes up none of the dark matter (fraction 0). Its occupancy is 0, so the Result fails. More generally, a heavy or subdominant species gives an occupancy far below 1. A WIMP at 100 GeV moving at 1e5 m/s has an occupancy of order 1e-20, for example. The huge occupancy comes only from the wild claim that all of dark matter is a particle light enough to have a kiloparsec wavelength.

```lean
/-- Standard local dark-matter density, 0.3 GeV/cm³, expressed in eV per m³. -/
def rhoLocal : ℝ := 3e14

/-- Mean number of quanta of the species inside one de Broglie volume λ³,
    at the local halo density (number density = fraction · ρ / m). -/
def occupancy (w : World) : ℝ :=
  w.fraction * rhoLocal / w.massEV * deBroglie w ^ 3

/-- The local halo holds at least 1e89 quanta of the species per de Broglie cell. -/
def Result (w : World) : Prop :=
  (1e89 : ℝ) ≤ occupancy w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict: not worth keeping.** The Result is a back-of-envelope number that the hypothesis's own numeric bounds force, and the physics is already well known.

**MATCH (NO):**
- The Result paragraph's "at least 1e89" matches `1e89 ≤ occupancy w`. But the title says "more than 1e89", which is a strict inequality that Lean does not prove.
- The English also claims things the Result does not contain. It says the species "acts as a classical field", that this "is the regime the wave picture needs", and that the result "explains why the species has to be a boson" via the Pauli 2s+1 limit. None of that is formalised. The `Even twiceSpin` conjunct is never used, and nothing about fermions or Pauli exclusion is in `Result`. Presenting the theorem as an explanation of bosonic statistics overstates it.

**FROM_WILD (NO):**
- `occupancy = fraction·ρ/m·λ³` with ρ fixed at 3e14. The hypothesis directly supplies `fraction = 1`, `m ≤ 1e-20` and `λ ≥ kpc/10`. Multiplying three given bounds by a constant (3e34 × 2.94e55 ≈ 8.8e89) is a one-line arithmetic instantiation. It derives nothing about how the wild claim behaves.
- The "kiloparsec wavelength" conjunct does most of the work, and it is a stipulated number, not derived physics. It bounds λ directly, so cubing it is mechanical.
- The physically interesting part, that ultralight bosons have huge occupancy and behave classically, is not what Lean checks. Lean checks only the product of the bounds.
- The counterexamples in "why the hypothesis is needed" (fraction 0, a 100 GeV WIMP) only show that the bounds matter. They don't make the consequence non-trivial.
- The cutoff 1e89 is chosen just under the product of the bounds. It is tuned, not natural.

**NOVELTY (KNOWN):**
- The huge occupation number per de Broglie volume is standard fuzzy dark matter lore. It is the usual argument for treating the field classically and for requiring a boson.
- Hui's review gives the scaling N_dB ~ (34 eV/m)⁴ (250 km/s / v)³ and says that for m ≪ 30 eV the occupancy is so large the particles are best described as classical waves ([arXiv:2101.11735](https://arxiv.org/pdf/2101.11735.pdf)). That includes the same m⁻⁴ dependence the Result's prose points to ("mass enters twice").
- The original Hui, Ostriker, Tremaine and Witten paper sets up the ultralight-boson / kpc-wavelength framing ([arXiv:1610.08297](https://arxiv.org/abs/1610.08297), [ar5iv](https://ar5iv.labs.arxiv.org/html/1610.08297)).
- The specific 1e89 cutoff is an artefact of the chosen bounds and has no independent physical meaning.

Sources:
- [arXiv:2101.11735 (Hui, Wave Dark Matter review)](https://arxiv.org/pdf/2101.11735.pdf)
- [arXiv:1610.08297 (Hui, Ostriker, Tremaine, Witten 2016)](https://arxiv.org/abs/1610.08297)
- [ar5iv HTML of 1610.08297](https://ar5iv.labs.arxiv.org/html/1610.08297)
