# Information loss makes two perfectly distinguishable infalling states indistinguishable

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [043-information-loss-makes-two-perfectly-distinguishable-infalli-try2.lean](043-information-loss-makes-two-perfectly-distinguishable-infalli-try2.lean)

## Result
Suppose evaporation sends some pure state to a mixed state. Then there are two infalling pure states φ and χ with these properties:
- They are normalised and orthogonal, so before collapse a single measurement tells them apart with certainty.
- Their final radiation states overlap: `Re Tr(evap(|φ⟩⟨φ|) · evap(|χ⟩⟨χ|)) > 0`.

For density matrices, this overlap is zero exactly when the supports are orthogonal. A positive overlap therefore means no measurement on the radiation can tell the two histories apart with certainty.

This says more than "one state becomes noisy". If one input loses purity, two different inputs that were perfectly distinguishable must collide. The radiation lives on a space of the same dimension, so the extra mixedness has nowhere else to go.

## How it follows from the hypothesis
1. **A basis containing ψ.** Take the normalised ψ from the hypothesis. Because ψ exists, n ≥ 1, so some index i0 exists. Set w = ψ − e_{i0}, τ = 1 − conj(ψ_{i0}) and u_k = e_k − (conj(w_k)/τ) w.
   - A direct computation gives ‖w‖² = τ + conj τ.
   - Then ⟨u_k,u_l⟩ = δ_kl + w_k conj(w_l)·(t·conj t·(τ+conj τ) − t − conj t), where t = τ⁻¹, and the bracket vanishes. So the u_k are orthonormal (`hhW_dot`, `hhT_inv`, `hhU_dot`).
   - Also u_{i0} = ψ. In the degenerate case τ = 0 this holds because w = 0 (`hhU_self`).
2. **The outputs are states.** Each σ_k = evap(|u_k⟩⟨u_k|) is positive semidefinite with trace 1. This uses that |u⟩⟨u| = A†A is positive, together with trace preservation (`pureState_psd`, `pureState_trace`).
3. **The purity of a state is at most 1.** In a positive semidefinite A, every 2×2 principal minor has nonnegative determinant, so |A_ij|² ≤ A_ii A_jj. Summing gives Tr A² ≤ (Tr A)² (`normSq_le_diag`, `purity_le_sq`).
4. **The summed output is large.** S = Σ_k σ_k is Hermitian with trace n. So Tr S² ≥ Σ_i (S_ii)² ≥ Σ_i (2 S_ii − 1) = n (`purity_ge`).
5. **Counting.** Expand Tr S² = Σ_{k,l} Re Tr(σ_k σ_l). Suppose no orthogonal pair had positive overlap. Then every off-diagonal term is ≤ 0, so n ≤ Σ_k Tr σ_k² ≤ (n − 1) + Tr σ_{i0}². That gives Tr σ_{i0}² ≥ 1 (`count_lemma`). But σ_{i0} = evap(|ψ⟩⟨ψ|), whose purity the hypothesis says is below 1 (`main`).

## Why the hypothesis is needed
Take the world where evaporation is the identity on a qubit. This is unitary evolution that keeps all information, in dimension 2. Every orthogonal pair keeps overlap Tr(|φ⟩⟨φ|χ⟩⟨χ|) = |⟨φ|χ⟩|² = 0, so the Result fails (`needs`).

The dimension is not what makes the result true: this world has n ≥ 2 and the conclusion still fails. The collision is forced by a pure state turning mixed.

The converse is false. The map ρ ↦ Tr(ρ)|0⟩⟨0| keeps every pure state pure but sends all inputs to the same output. So the Result does not imply the hypothesis.

```lean
open Matrix
open scoped ComplexOrder

/-- Hilbert-Schmidt overlap `Re Tr(ρ σ)`. For two density matrices it is `0` exactly
when they have orthogonal supports, i.e. when one measurement tells them apart
with certainty. -/
def overlap {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (ρ * σ).trace.re

/-- Two orthogonal (perfectly distinguishable) normalised infalling pure states
whose final radiation states overlap, so they can no longer be told apart with
certainty. -/
def Result (w : World) : Prop :=
  ∃ φ χ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 ∧ star χ ⬝ᵥ χ = 1 ∧ star φ ⬝ᵥ χ = 0 ∧
    0 < overlap (w.evap (pureState φ)) (w.evap (pureState χ))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The body of the English text describes Result correctly: two orthonormal inputs whose outputs have Re Tr(σφσχ) > 0, meaning their supports are not orthogonal and no measurement tells them apart with certainty. The headline overclaims, though. "Information loss makes two perfectly distinguishable infalling states *indistinguishable*" is not what Result says. Result only says the outputs are not *perfectly* distinguishable, and the overlap can be as small as you like. The prose also contradicts itself: it says the mixedness "has nowhere else to go" *because the radiation lives on a space of the same dimension*, then says "the dimension is not what makes the result true". The first statement is the honest one (see below). Since the task requires "no more" than Result, I answer NO.
- **From the wild part.** Once the modelling choices are made, Result is basic linear algebra about any positive, trace-preserving linear map from ℂⁿ to the same ℂⁿ.
  - Short proof: put ψ in an orthonormal basis u₁..uₙ. If the n outputs σₖ were pairwise orthogonal, each would be a nonzero PSD matrix with support orthogonal to the others. n such supports in an n-dimensional space must each have rank 1, so every σₖ, including evap(|ψ⟩⟨ψ|), would be pure. The contrapositive is Result.
  - The physics plays no role. "Black holes destroy information" is just a label for "some pure state is not sent to a pure one". This is a standard property of channels that don't preserve purity, the same idea behind "orthogonality-preserving ⇒ isometric conjugation" (Wigner/Uhlhorn-type results).
  - The key point against it: the conclusion depends on the modelling choice that the input and output Hilbert spaces have equal dimension, not on information loss. In Hawking's real setting the "out" space is not the "in" space. Take ρ ↦ ρ ⊗ I/2 into a larger space. It sends every pure state to a mixed state, so in the physical sense information goes to the environment. Yet it keeps every orthogonal pair perfectly distinguishable. So mixedness by itself does not force distinguishable histories to collide. Only the artificial n → n setup does.
  - The `needs` countermodel (the identity on a qubit) only shows that Result can fail. It doesn't show Result depends on anything specific to black holes.
- **Novelty.** The mathematical content is known. Purity- and orthogonality-preserving channels are characterised as isometric conjugations or replacement channels; see arXiv 2601.10943 (Thm 2, pure → pure) and arXiv 2608.30697 (App. A, orthogonality-preserving CPTP maps are isometric). Reversibility with respect to orthogonal families is covered in arXiv 1203.0262. The weaker statement here, for positive trace-preserving maps from n to n dimensions, is a textbook dimension count. I found no paper stating it in exactly this black-hole form. That is because it isn't a black-hole result, not because it's new.
- **Verdict:** don't keep it. The theorem is a correct, decorated lemma about non-purity-preserving maps from n to n dimensions. Its physical reading, that information loss causes distinguishable histories to collide, is false once the output space is allowed to differ from the input space, as it does in actual evaporation.

Searches: "quantum channel maps orthogonal pure states to orthogonal states implies pure outputs isometry Wigner theorem orthogonality preserving".

Sources:
- [Flatness-Preserving Operations (arXiv 2608.30697)](https://arxiv.org/pdf/2608.30697)
- [arXiv 2601.10943](https://arxiv.org/pdf/2601.10943)
- [Reversibility conditions for quantum channels (arXiv 1203.0262)](https://arxiv.org/pdf/1203.0262)
- [Degradable channels via pure-to-product isometries (arXiv 1511.05532)](https://arxiv.org/pdf/1511.05532)
- [Unruh & Wald, Information loss (arXiv 1703.02140)](https://arxiv.org/abs/1703.02140)
