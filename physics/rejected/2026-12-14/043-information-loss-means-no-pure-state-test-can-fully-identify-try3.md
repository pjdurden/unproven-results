# Information loss means no pure-state test can fully identify the radiation

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [043-information-loss-means-no-pure-state-test-can-fully-identify-try3.lean](043-information-loss-means-no-pure-state-test-can-fully-identify-try3.lean)

## Result
Suppose evaporation sends some pure state to a mixed one. Then there is a normalised infalling pure state ψ and a number δ < 1 with the following property: for every normalised pure state φ of the outgoing radiation, the fidelity ⟨φ|evap(|ψ⟩⟨ψ|)|φ⟩ is at most δ.

Physically, a yes/no detector tuned to any single radiation state φ fails on this radiation with probability at least 1 − δ > 0. This bound is uniform over all detectors. So no detector, however finely tuned, can confirm with certainty what came out of the black hole.

The proof gives an explicit value, δ = √(Tr ρ²), where ρ is the final radiation state. In other words, the best single-state fidelity is at most the square root of the purity.

## How it follows from the hypothesis
1. The hypothesis gives a normalised ψ with purity(ρ) < 1, where ρ = evap(|ψ⟩⟨ψ|). The state |ψ⟩⟨ψ| is positive semidefinite (`pure_psd`). Since evaporation preserves positivity, ρ is positive semidefinite and so Hermitian.
2. Because ρ is Hermitian, its purity is the sum of the squared entries: Tr ρ² = Σᵢⱼ |ρᵢⱼ|² (`purity_eq`). In particular, the purity is at least 0.
3. Write the fidelity as an entrywise sum: f = ⟨φ|ρ|φ⟩ = Σᵢⱼ Re(ρᵢⱼ · conj(uᵢⱼ)), where uᵢⱼ = φᵢ·conj(φⱼ) (`fid_eq`). Normalising φ gives Σᵢⱼ |uᵢⱼ|² = (Σ|φᵢ|²)² = 1 (`normSq_double`, `normSq_unit`).
4. The distance Σᵢⱼ |ρᵢⱼ − f·uᵢⱼ|² is at least 0. Expanding each term (`term_id`) turns this into Tr ρ² + f² − 2f² ≥ 0, which gives f² ≤ Tr ρ² (`fid_sq_le`).
5. Set δ = √(Tr ρ²). Since 0 ≤ Tr ρ² < 1, we get δ < 1. For every normalised φ, f ≤ |f| ≤ √(Tr ρ²) = δ.

## Why the hypothesis is needed
In the unitary world (the identity map), every normalised ψ is mapped to |ψ⟩⟨ψ|. Testing the radiation against φ = ψ gives fidelity (⟨ψ|ψ⟩)² = 1 (`fid_pure`), so no δ < 1 can work and Result fails.

Result also fails for the map that resets every state to |0⟩⟨0|. That map is not unitary but keeps pure states pure, and the |0⟩ detector fires with certainty. So the gap comes from pure states turning mixed, not just from evolution failing to be unitary.

```lean
open Matrix
open scoped ComplexOrder

/-- Probability that a detector tuned to the pure state `φ` fires on the state `ρ`. -/
def fidelity {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (φ : Fin n → ℂ) : ℝ :=
  (star φ ⬝ᵥ (ρ *ᵥ φ)).re

/-- Some infalling pure state produces radiation that every pure-state test
misidentifies with probability bounded away from zero, uniformly in the test. -/
def Result (w : World) : Prop :=
  ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ∃ δ : ℝ, δ < 1 ∧
    ∀ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 → fidelity (w.evap (pureState ψ)) φ ≤ δ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says: there is a normalised ψ and a δ < 1 such that ⟨φ|ρ|φ⟩ ≤ δ for every normalised φ. The extra line "δ = √(Tr ρ²)" is presented as what the proof gives, not as part of the claim, so it does not overstate. The detector reading (failure probability ≥ 1 − δ, the same for every detector) is correct. The counterexamples in "Why the hypothesis is needed" are also correct: the identity map, and the reset map ρ ↦ Tr(ρ)|0⟩⟨0|, which is linear, preserves trace and positivity, and sends pure states to pure states.
- **Not from the wild part. This is a restatement in other words.** Positivity and trace preservation are modelling assumptions, and they make ρ a density matrix with trace 1. For such a matrix, Tr ρ² < 1 holds exactly when the largest eigenvalue λ_max is below 1. The largest value of ⟨φ|ρ|φ⟩ over unit vectors φ is λ_max. So "some pure state goes to a mixed state" and "some output has best pure-state fidelity below 1" are the same statement. The proof is the textbook bound ⟨φ|ρ|φ⟩ ≤ λ_max ≤ √(Σλᵢ²) = √(Tr ρ²), written as a Cauchy–Schwarz argument over matrix entries. Nothing about black holes, evaporation or non-unitarity is used beyond the purity inequality, so the hypothesis is only a renamed premise. The physics sentence "no detector can confirm what came out" just repeats what "mixed state" means.
- **Novelty.** Standard quantum-information material: the closest pure state to ρ is its top eigenvector, with fidelity λ_max (e.g. arXiv 2305.05019, Prop. 1). λ_max ≤ √(Tr ρ²) follows in one line from λ_max² ≤ Σλᵢ². I didn't find a source that states the √purity bound by itself, but that's because it's trivial, not because it's new. Search used: "maximum fidelity with pure state equals largest eigenvalue density matrix bounded by square root of purity".
- **Verdict:** don't keep it. It's correct but empty: an elementary linear-algebra fact presented as a consequence of information loss.

Sources:
- [arXiv 2305.05019 (closest pure state is the top eigenvector, fidelity = λ_max)](https://arxiv.org/pdf/2305.05019)
- [arXiv 1410.6820 (eigenvalue–purity relations)](https://arxiv.org/pdf/1410.6820)
- [Fidelity of quantum states (Wikipedia)](https://en.wikipedia.org/wiki/Fidelity_of_quantum_states)
- [IBM Quantum Learning: fidelity](https://quantum.cloud.ibm.com/learning/en/courses/general-formulation-of-quantum-information/purifications-and-fidelity/fidelity)
