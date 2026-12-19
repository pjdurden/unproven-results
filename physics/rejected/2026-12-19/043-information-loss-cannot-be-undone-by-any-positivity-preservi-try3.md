# Information loss cannot be undone by any positivity-preserving decoder

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [043-information-loss-cannot-be-undone-by-any-positivity-preservi-try3.lean](043-information-loss-cannot-be-undone-by-any-positivity-preservi-try3.lean)

## Result

Suppose evaporation sends some normalised pure infalling state to a mixed state. Then there is no linear map R that preserves positivity and satisfies R(evap ρ) = ρ for every ρ. In physical terms, no decoder acting on the final radiation can rebuild the infalling state, even in principle. R only has to preserve positivity. It need not be completely positive or trace preserving. R and evap are linear and density matrices span all matrices, so recovering every density matrix is the same as recovering every matrix.

This is a stronger claim than "evolution is not unitary." It rules out every positive inverse, not only conjugation by a unitary. Some non-unitary maps lose no information because they have a positive inverse. The transpose is one example. The hypothesis is what rules those maps out.

## How it follows from the hypothesis

1. **The decoder is a two-sided inverse.** If R ∘ evap = id, then evap is injective. The space of matrices is finite-dimensional, so evap is also surjective. Therefore evap ∘ R = id (`evap_inv`).
2. **The mixed output contains a rank-one piece.** Let X = evap(|ψ⟩⟨ψ|) be the lossy output. X is positive semidefinite with trace 1. By the spectral theorem, X = U D U† with U unitary and D diagonal with non-negative entries. Some eigenvalue d_i is nonzero. Set Y = U (d_i E_ii) U†. Then Y ≥ 0, X − Y ≥ 0, Tr(Y²) = (Tr Y)² = d_i², and Tr Y ≠ 0 (`rank_one_piece`, using the helpers `conj_trace` and `conj_sq`).
3. **Decode the two pieces.** R(Y) and R(X − Y) are positive semidefinite, and their sum is R(X) = |ψ⟩⟨ψ|.
4. **A pure state has no proper parts.** If A ≥ 0 and |ψ⟩⟨ψ| − A ≥ 0, then A = c|ψ⟩⟨ψ| (`face_of_pure`). Proof: for every u ⊥ ψ we get ⟨u|A|u⟩ ≤ 0, so Au = 0. Hence A = (Aψ)ψ†. Hermiticity and ⟨ψ|ψ⟩ = 1 then force Aψ = cψ.
5. **Re-encode.** By step 1, Y = evap(R(Y)) = c · evap(|ψ⟩⟨ψ|) = c X.
6. **Compare traces.** Tr Y = c Tr X = c, so c ≠ 0. Also Tr(Y²) = c² Tr(X²), and Tr(Y²) = (Tr Y)² = c². So Tr(X²) = 1, which contradicts purity(X) < 1.

## Why the hypothesis is needed

In `unitaryWorld` the evolution is the identity. There R = id preserves positivity and recovers every state, so `Result` fails. The converse of the theorem is also false. The reset map ρ ↦ Tr(ρ)|0⟩⟨0| sends pure states to pure states, yet it cannot be inverted. The proof uses mixedness in step 6. If no information were lost, Tr(X²) = 1 would give no contradiction.

```lean
open Matrix
open scoped ComplexOrder

/-- No positivity-preserving linear decoder acting on the final radiation
recovers the infalling state. -/
def Result (w : World) : Prop :=
  ¬ ∃ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) ∧
    ∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, R (w.evap ρ) = ρ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal `Result` says something narrow: no linear decoder R on the same ℂ^n that preserves positivity satisfies R∘evap = id. The first paragraph of the English says this correctly. The sentence "in physical terms, no decoder acting on the final radiation can rebuild the infalling state, even in principle" claims much more. It covers nonlinear decoders, decoders on a larger space (radiation plus purifier, early-time correlations, remnants) and decoders that only work on part of the state space. `Result` excludes none of these. A hostile reading therefore finds the claim larger than the formal statement.
- **FROM_WILD.** The Hawking/Unruh–Wald physics never enters. In this model the "hypothesis" is just the property "evap is a positive, trace-preserving linear map that sends some pure state to a mixed one." The theorem is then the contrapositive of a standard fact. If a positive map on M_n has a positive inverse, it is an order automorphism. By Kadison's theorem it is then a Jordan *-automorphism, meaning ρ ↦ UρU† or ρ ↦ Uρᵀ U† with U unitary. Both forms preserve purity. The theorem is pure mathematics about positive maps, applied to a map we have chosen to call black-hole evaporation. The physics interpretation is decorative: any noisy channel, such as a depolarizing fibre or a thermal bath, gives the same result. The English write-up's own remark that "the transpose is one example" of a non-unitary map with a positive inverse is exactly the Jordan-automorphism dichotomy.
- **NOVELTY.** The result is classical. Kadison (1951/1965) showed that order isomorphisms are Jordan *-isomorphisms. Wigner-type and Šemrl-type theorems say that order- and spectrum-preserving bijections on positive operators are unitary or antiunitary conjugations. The quantum-information folklore says a channel with a physical (positive) inverse is unitary or antiunitary. Nayak–Sen (quant-ph/0605041) prove this for channels whose inverse is completely positive.
- I ran one search: "positive map with positive inverse is Jordan automorphism unitary or antiunitary conjugation quantum channel invertible". None of the hits states the exact "positive linear left inverse" wording for channels. They do give the theorem it is a contrapositive of.
- **Verdict:** not worth keeping. The result is a correct but well-known piece of linear algebra about positive maps, and it does not depend on whether black holes actually destroy information.

Sources:
- [Šemrl, order and spectrum preserving maps on positive operators](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2791F077F81C5411CF45F7F5A39A0E72/S0008414X00015285a.pdf/order-and-spectrum-preserving-maps-on-positive-operators.pdf)
- [Order automorphisms of the set of bounded observables (math/0108058)](https://arxiv.org/pdf/math/0108058)
- [Wigner's Theorem and geometry of extreme positive maps (0904.4589)](https://arxiv.org/pdf/0904.4589)
- [Jordan maps on standard operator algebras (math/0108057)](https://arxiv.org/pdf/math/0108057)
- [Positive maps, states, entanglement and all that (quant-ph/0411043)](https://arxiv.org/pdf/quant-ph/0411043)
- [Hypothesis source: Unruh–Wald, arXiv:1703.02140](https://arxiv.org/abs/1703.02140)
