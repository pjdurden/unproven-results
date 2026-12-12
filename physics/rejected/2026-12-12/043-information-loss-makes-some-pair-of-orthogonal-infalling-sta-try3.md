# Information loss makes some pair of orthogonal infalling states produce overlapping radiation

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [043-information-loss-makes-some-pair-of-orthogonal-infalling-sta-try3.lean](043-information-loss-makes-some-pair-of-orthogonal-infalling-sta-try3.lean)

## Result
Suppose evaporation sends some pure state to a mixed state. Then there are two orthogonal infalling pure states `u ⊥ v` whose final radiation states overlap: `Re Tr(evap(|u⟩⟨u|) · evap(|v⟩⟨v|)) > 0`.

For density matrices, `Tr(ρ₁ρ₂) = 0` holds exactly when the two supports are orthogonal. That is also exactly when some measurement can tell the two states apart with certainty. So the Result says this: if information is lost for one state, then two infalling configurations that could be told apart perfectly leave radiation that no measurement can tell apart with certainty. The state that loses purity can be any pure state. The pair that becomes confusable is a different, orthogonal pair, and the theorem proves that such a pair exists.

## How it follows from the hypothesis
1. Suppose the Result is false (`N`). Then every orthogonal pair `u ⊥ v` has `Re Tr(σ_u σ_v) ≤ 0`, where `σ_u = evap(|u⟩⟨u|)`.
2. Frame identity (`frame`, `fvec_orth`): take any vector `u` and let `c = ⟨u|u⟩`. Set `B = c·I − |u⟩⟨u|`. Each column `f_k` of `B` is orthogonal to `u`, and `c|u⟩⟨u| + Σ_k |f_k⟩⟨f_k| = c²·I`. The proof uses `B = B†` and `(|u⟩⟨u|)² = c|u⟩⟨u|`.
3. Apply `evap` to the frame identity, multiply on the left by `σ_u` and take the real trace. Write `M = evap(I)`. Step 1 then gives `c² Tr(σ_u M) ≤ c Tr(σ_u²)` (`key_bound`).
4. Purity bound (`minor`, `purity_le`): for a positive semidefinite `X`, every 2×2 principal minor is nonnegative, so `Tr(X²) ≤ (Tr X)²`. Trace preservation gives `Tr σ_u = ⟨u|u⟩`. With step 3 this gives `Tr(σ_u M) ≤ ⟨u|u⟩`. The case `u = 0` is handled separately (`term_bound`).
5. `M = evap(I)` is positive, and probability conservation gives it trace `n`. The terms `|M_ij|²` are nonnegative and `Σ(M_ii − 1)² ≥ 0`, so `Tr(M²) ≥ n` (`trace_sq_ge`).
6. Use the frame for the normalised `ψ` from the hypothesis. Then `M = σ_ψ + Σ_k σ_{f_k}` and `Σ_k ⟨f_k|f_k⟩ = n − 1`. So `Tr(M²) = Tr(σ_ψ M) + Σ_k Tr(σ_{f_k} M) ≤ Tr(σ_ψ²) + (n − 1) < n`, because `σ_ψ` is mixed. This contradicts step 5.

## Why the hypothesis is needed
Under unitary evolution, orthogonal pure states stay orthogonal, so `Tr(ρ_u ρ_v) = |⟨u|v⟩|² = 0`. The proof of `needs` uses the identity evolution on a qubit. It shows that `|u⟩⟨u|·|v⟩⟨v| = 0` whenever `⟨u|v⟩ = 0`, so the Result fails in that world.

In step 6, the mixedness of `σ_ψ` is the only thing that pushes the total strictly below `n`, the lower bound that probability conservation forces. The converse is false, so the Result does not just restate the hypothesis. The reset map `ρ ↦ Tr(ρ)|0⟩⟨0|` keeps every pure state pure, yet it sends every orthogonal pair to the same output.

```lean
open Matrix
open scoped ComplexOrder

/-- Hilbert-Schmidt overlap `Re Tr(AB)`. For two density matrices it vanishes exactly
when they have orthogonal supports, i.e. when they are perfectly distinguishable. -/
def overlap {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ := (A * B).trace.re

/-- Some pair of orthogonal (perfectly distinguishable) infalling pure states produces
radiation states with nonzero overlap (not perfectly distinguishable). -/
def Result (w : World) : Prop :=
  ∃ u v : Fin w.n → ℂ, star u ⬝ᵥ v = 0 ∧
    0 < overlap (w.evap (pureState u)) (w.evap (pureState v))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches `Result`: some orthogonal pair `u ⊥ v` gives `Re Tr(σ_u σ_v) > 0`. The gloss "not perfectly distinguishable" is correct for positive semidefinite outputs. The aside about the reset map is a true statement about the converse and doesn't add anything to the claim.
- **From_wild: no.**
  - **Proved by counting dimensions.** `Result` is the contrapositive of "if a positive, trace-preserving map keeps orthogonal pure states orthogonal, it keeps pure states pure." In the model's setting, where input and output are both ℂⁿ, that takes a couple of lines. Take the normalised ψ and extend it to an orthonormal basis. If the outputs had pairwise zero overlap, they would be n positive semidefinite matrices of trace 1 with mutually orthogonal supports inside ℂⁿ. Each would then have to be rank 1, so σ_ψ would be pure. So the result follows from the modelling assumptions (positivity, trace preservation, same dimension) plus elementary linear algebra. The frame and purity-bound argument is a long way round this pigeonhole fact.
  - **Restatement.** Physically, the result just restates the hypothesis. "Information is destroyed" and "perfectly distinguishable inputs become indistinguishable" are the standard equivalent ways of saying the map is not unitary. Nothing in it touches what makes the hypothesis wild: semiclassical evaporation versus holography, Unruh–Wald's arguments, or any physics of black holes. It holds for any non-purity-preserving positive trace-preserving map, for example a depolarising channel in a lab.
  - **Modelling artefact.** Making the input and output spaces the same size is what turns this into pigeonhole counting. In Hawking's real setting, infalling matter and outgoing radiation live on different Hilbert spaces, and the counting argument doesn't carry over directly.
- **Novelty: known.** Busch et al., "Stochastic Isometries in Quantum Mechanics," show that for positive, trace-preserving maps, preserving orthogonality on pure pairs is equivalent to being an isometry. In finite dimensions, those isometric maps are unitary or antiunitary conjugations, which keep pure states pure. `Result` is the contrapositive of that, specialised to a black-hole label. Related: the classification of pureness-preserving stochastic maps in arXiv:1903.11369, and Wigner-type theorems in general.
- **Verdict:** don't keep it. It's a textbook fact about positive maps with a black-hole name on it, and it gives no new handle on the information paradox.

Searches: "positive trace-preserving map preserves orthogonality of pure states implies pure states mapped to pure states"
- https://arxiv.org/abs/1303.6624 ([Stochastic Isometries in Quantum Mechanics](https://arxiv.org/pdf/1303.6624))
- https://arxiv.org/pdf/1903.11369 ([A class of stochastic products on the convex set of quantum states](https://arxiv.org/pdf/1903.11369))
- https://arxiv.org/pdf/quant-ph/9911086 ([Deterministic Quantum State Transformations](https://arxiv.org/pdf/quant-ph/9911086))
- https://en.wikipedia.org/wiki/Quantum_operation ([Quantum operation](https://en.wikipedia.org/wiki/Quantum_operation))
