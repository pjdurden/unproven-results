# Black hole information loss rules out Hilbert–Schmidt non-expanding decoders

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [043-black-hole-information-loss-rules-out-hilbert-schmidt-non-ex-try1.lean](043-black-hole-information-loss-rules-out-hilbert-schmidt-non-ex-try1.lean)

## Result
Assume some pure infalling state comes out of evaporation as a mixed state. Take any linear decoder `R` that acts on the radiation and never increases the squared Hilbert–Schmidt norm ‖X‖²_HS = Re Tr(X†X) of any operator X. Then there is a normalised pure infalling state ψ that `R` cannot reconstruct: R(evap(|ψ⟩⟨ψ|)) ≠ |ψ⟩⟨ψ|.

For example, every unitary conjugation X ↦ U X U† keeps this norm unchanged. So the result rules out recovery by any unitary post-processing of the radiation, and also by any other decoder that does not expand this norm. The decoder can be chosen with full knowledge of `evap`.

## How it follows from the hypothesis
1. The hypothesis gives a unit vector ψ with purity(evap P) < 1, where P = |ψ⟩⟨ψ|.
2. For a unit vector, P·P = P: the (i,j) entry is ψᵢ ψ̄ⱼ Σₖ ψ̄ₖψₖ = ψᵢ ψ̄ⱼ (`pure_idem`).
3. Tr P = Σ ψᵢψ̄ᵢ = 1 (`pure_trace`), so purity(P) = 1 (`purity_pureState`).
4. P is positive semidefinite (`pure_psd`). Because `evap` preserves positivity, evap P is also positive semidefinite, and so it is Hermitian.
5. For a Hermitian X, ‖X‖²_HS = Re Tr(X X) = purity(X) (`hs_eq_purity`). So ‖P‖²_HS = 1 and ‖evap P‖²_HS < 1.
6. Suppose R(evap P) = P. Then non-expansion gives 1 = ‖P‖²_HS = ‖R(evap P)‖²_HS ≤ ‖evap P‖²_HS < 1, which is a contradiction.

## Why the hypothesis is needed
In `unitaryWorld`, evaporation is the identity. The decoder R = id does not expand the norm, and it reconstructs every state exactly, so Result fails there. Without a pure state turning mixed, no Hilbert–Schmidt contraction argument applies: unitary-type evolution can be undone by a norm-preserving decoder.

```lean
open Matrix
open scoped ComplexOrder

/-- Squared Hilbert–Schmidt norm `Re Tr(X† X)`. -/
def hsNormSq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Xᴴ * X).trace.re

/-- No decoder acting on the radiation that never expands the Hilbert–Schmidt
norm can reconstruct every pure infalling state. -/
def Result (w : World) : Prop :=
  ∀ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ X, hsNormSq (R X) ≤ hsNormSq X) →
    ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ R (w.evap (pureState ψ)) ≠ pureState ψ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says what `Result` says. It quantifies over all linear maps R with hsNormSq(R X) ≤ hsNormSq X, and it doesn't claim this covers general quantum recovery channels. It only claims unitary conjugation and other maps that don't expand the HS norm, which is true. One caveat on the framing: the English heading "Black hole information loss rules out…" is larger than what is proved. Ruling out HS-non-expanding decoders is a weak no-go. A general CPTP recovery map is not HS-non-expanding (a replace-with-a-pure-state channel raises purity), so it is not covered. Linear inverses of partial depolarisation also expand the norm, so they are not covered either. Since the English body is stated carefully, I let MATCH pass.
- **FROM_WILD: NO.** The argument is one line of standard maths. For Hermitian X, ‖X‖²_HS = Tr X² = purity. So a map that never increases the norm can never increase purity, and so it can't send a state with purity < 1 back to a state with purity 1. The hypothesis is used only for its literal content, "purity(evap P) < 1 for some pure P". The result is just the contrapositive of the definition: "purity dropped, so no purity-non-increasing map can undo it." Nothing depends on black holes, evaporation, or the wild physics. `evap` could be any positivity-preserving map, and the result would hold for any map that lowers some purity. The physics content ("not unitary, so it can't be undone unitarily") is a restatement of the hypothesis itself. It is also no stronger than the standard statement that Hawking's $-matrix has no inverse. The `pos_pres` assumption is used only to get Hermiticity, which is a modelling assumption, not the wild part.
- **NOVELTY: KNOWN.** Two standard facts already cover this. Purity Tr ρ² does not increase under unital channels, and no channel can purify an unknown mixed state ([quant-ph/0411119](https://arxiv.org/abs/quant-ph/0411119), [quant-ph/0509100](https://www.arxiv.org/pdf/quant-ph/0509100), [quant-ph/0508106](https://www.arxiv.org/pdf/quant-ph/0508106), [2104.03844](https://arxiv.org/pdf/2104.03844), [2509.21111](https://arxiv.org/pdf/2509.21111v1)). The literature also already says that pure→mixed evaporation means the superscattering matrix has no inverse ([hep-th/9401109](https://arxiv.org/abs/hep-th/9401109), [hep-th/9307079](https://arxiv.org/pdf/hep-th/9307079), [hep-th/9501071](https://arxiv.org/pdf/hep-th/9501071), [2310.03607](https://arxiv.org/pdf/2310.03607)). I found no source that states this exact HS-contraction lemma, but it is an immediate corollary of the facts above.
- **Verdict:** not worth keeping. It's a faithfully stated but near-tautological restatement of "non-unitary".

Searches run: "purity Tr(rho^2) non-increasing under Hilbert-Schmidt contraction unital channel…"; "Hawking superscattering $-matrix not invertible pure to mixed…".
