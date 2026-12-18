# Information destruction rules out any positive recovery map for the radiation

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [043-information-destruction-rules-out-any-positive-recovery-map-try2.lean](043-information-destruction-rules-out-any-positive-recovery-map-try2.lean)

## Result
Suppose evaporation sends some normalised pure state to a mixed state. Then no linear map R on matrices can both preserve positivity and satisfy R(evap ρ) = ρ for every ρ. R does not need to preserve trace or be completely positive for this to hold. So no later physical operation of any kind can rebuild the infalling state from the Hawking radiation. That includes non-unitary operations, and even maps that are positive but not completely positive.

This is stronger than "the evolution is not unitary." Take the partially depolarising map ρ ↦ (1−p)ρ + p·Tr(ρ)·I/n with 0 < p < 1. It is not unitary, but it is injective, and its linear inverse exists. That inverse just fails to be positive. The result shows the same thing happens in general: once a single pure state turns mixed, no left inverse of evap can be positive.

## How it follows from the hypothesis
1. **E∘R = id.** If R∘evap = id, then evap is injective. On the finite-dimensional matrix space, injective implies surjective, so evap∘R = id as well (`hinj`, `hsurj`, `hER`).
2. **The output state.** Let σ = evap(|ψ⟩⟨ψ|). It is positive semidefinite (`rank1_psd`, `pos_pres`) and has trace 1 (`trace_rank1`, `trace_pres`).
3. **A direction where σ is nonzero.** Since Tr σ = 1, some diagonal entry σᵢᵢ is nonzero. For x = eᵢ we get ⟨x,σx⟩ = σᵢᵢ = a, with a > 0 real (`quad_single`, `cnonneg`).
4. **Cauchy–Schwarz step.** Let v = σx. Then B' = a⁻¹|v⟩⟨v| satisfies 0 ≤ B' ≤ σ. The proof expands ⟨z,σz⟩ ≥ 0 for z = a·y − ⟨x,σy⟩·x (`schur`).
5. **Applying R.** Since R(σ) = |ψ⟩⟨ψ| and R is positive, 0 ≤ R(B') ≤ |ψ⟩⟨ψ|.
6. **A pure state is extremal.** If 0 ≤ B ≤ |ψ⟩⟨ψ|, then B sends every vector orthogonal to ψ to zero, so B = |Bψ⟩⟨ψ| (`pure_extreme`, `mat_ext`). Since B is Hermitian, B = c|ψ⟩⟨ψ| (`rank1_prop`).
7. **Pulling back.** Apply evap and use step 1: B' = evap(R B') = c·σ. Evaluating at x shows c ≠ 0, so σ = c⁻¹a⁻¹|v⟩⟨v| has rank one.
8. **Contradiction.** A rank-one state with trace 1 has Tr σ² = (Tr σ)² = 1 (`rank1_sq`, `pure_of_rank1`). That contradicts purity < 1.

## Why the hypothesis is needed
In `unitaryWorld`, evaporation is the identity map. There R = id is a positive linear map with R∘evap = id, so the Result fails. Without information loss, recovery is possible. The hypothesis is what rules out every positive decoder.

```lean
open Matrix
open scoped ComplexOrder

/-- No positive linear operation recovers the infalling state from the radiation. -/
def Result (w : World) : Prop :=
  ¬ ∃ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) ∧
    ∀ ρ, R (w.evap ρ) = ρ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` only says this: there is no linear map R that sends positive semidefinite (PSD) matrices to PSD matrices and satisfies R∘evap = id. The first paragraph of the English matches that. Then it says "no later physical operation **of any kind** can rebuild the infalling state from the Hawking radiation." That claim reaches beyond the model in three ways.
  - The model has only one Hilbert space, so input and output are the same. There are no black-hole interior degrees of freedom, no partial evaporation, no remnants and no environment.
  - It only rules out a left inverse that works on all states. It does not rule out recovering a code subspace or recovering approximately, and those are the cases physicists actually argue about.
  - "Of any kind" also suggests operations outside linear positive maps on this same space.
  
  A referee would also object to "this is stronger than 'the evolution is not unitary'." It is not stronger in any interesting sense: the conclusion is just the contrapositive of "a positive map with a positive inverse preserves pure states." Because the English claims more than the Lean says, the answer is NO.

- **FROM_WILD.** The proof does use the hypothesis, but only as a purely mathematical premise: a linear, trace-preserving, positive map sends one pure state to a mixed state. The wild part is the physics claim that black holes really do this, and the proof never touches it.
  - What it proves is standard linear algebra. If evap and R are positive and mutually inverse, evap is an order automorphism of the PSD cone. Such maps preserve the cone's extreme rays, which are the rank-one projectors, so pure states go to pure states.
  - The order-automorphism fact is classical (linear preservers of the PSD cone have the form X ↦ AXA* or AXᵀA*). Its quantum-information version is textbook: an invertible channel has a physical inverse only if it is unitary, by Wigner's theorem.
  - The same theorem would hold for any non-pure-state-preserving positive map, for example a noisy optical fibre. Nothing in the proof is about black holes, so the "black hole" label is decoration.
  - The `unitaryWorld` "necessity" witness is a 1-dimensional identity map. That is trivial: in dimension 1 every pure state is the only state.

- **NOVELTY.** The result is known in substance. One possible gap: the sources found state the inverse as completely positive, while this proof only needs a positive inverse. But the positive case follows directly from the classical PSD-cone preserver theorem, so it is not a new result.
  - [quant-ph/0505095](https://arxiv.org/pdf/quant-ph/0505095): attributes to Wigner that an invertible channel has a CP inverse only if it is unitary, and notes that the inverse of a non-unitary invertible channel is not positive.
  - [arXiv:0710.4554](https://arxiv.org/pdf/0710.4554): shows invertible trace-preserving CP maps send pure states one-to-one onto pure states, then concludes they are unitary.
  - [arXiv:1505.00461](https://arxiv.org/pdf/1505.00461): lists equivalent conditions for a channel to be unitary, including having a channel inverse and preserving purity.
  - [nLab: unitary quantum channel](https://ncatlab.org/nlab/show/unitary+quantum+channels): states that invertible quantum channels are unitary.
  - Search run: "quantum channel with positive inverse must be unitary; positive map whose inverse is positive preserves rank-one pure states."

- **Verdict: not worth keeping.** It is a correct but known linear-algebra fact with black-hole wording on top, and the English overstates what it proves.
