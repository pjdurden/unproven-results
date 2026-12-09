# If evaporation turns a pure state into a mixed one, no physical decoding of the radiation can recover the infalling state

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [043-if-evaporation-turns-a-pure-state-into-a-mixed-one-no-physic-try2.lean](043-if-evaporation-turns-a-pure-state-into-a-mixed-one-no-physic-try2.lean)

## Result
Suppose a linear map R on density matrices undoes evaporation exactly, so R(evap ρ) = ρ for every ρ. Then R sends some positive semidefinite matrix to a matrix that is not positive semidefinite. So any exact decoder of the Hawking radiation gives negative "probabilities" for some physical state, which means it is not a physical process. This holds even when evap is invertible as a linear map, which a partial depolarising channel is. R is not assumed to be trace preserving or completely positive. The result rules out even plain positivity.

## How it follows from the hypothesis
1. Take the pure state P = |ψ⟩⟨ψ| from the hypothesis and set σ = evap(P). Then σ is positive semidefinite, has trace 1, and has Tr σ² < 1. Suppose, for contradiction, that R is positive and R∘evap = id.
2. Some diagonal entry σ_ii is positive. Rescaling the basis vector e_i by 1/√σ_ii gives a vector v with v†σv = 1 (`exists_unit_q`).
3. Schur-complement step. Let u = σv and τ = |u⟩⟨u|. Then τ is positive semidefinite (`vmv_psd`). So is σ − τ, which follows by expanding the quadratic form of σ at x − (u†x)v (`schur_psd`).
4. Apply R. R(τ) and R(σ − τ) are positive semidefinite, and their sum is R(σ) = P.
5. A pure state cannot be split non-trivially. If 0 ≤ X ≤ P, then X sends every vector orthogonal to ψ to zero. Because X is Hermitian, this forces X = cP (`mulVec_eq_of_le_pure`, `pure_face`). So R(τ) = cP = R(cσ).
6. R is surjective, because R(evap ρ) = ρ. A surjective linear map on a finite-dimensional space is also injective, so τ = cσ.
7. c ≠ 0, because τv = u and v†u = 1. So σ = c⁻¹|u⟩⟨u| has rank one. For a rank-one matrix, Tr(σ²) = (Tr σ)² = 1 (`tr_sq_vmv`). This contradicts purity < 1.

## Why the hypothesis is needed
In `unitaryWorld`, the identity map undoes the evolution and is positive, so the Result fails there. The proof uses the mixedness of evap(P) in exactly one place: it gives the decomposition σ = τ + (σ − τ), whose parts are not proportional to σ. Positivity of R would carry this decomposition over to the pure state P, and a pure state has no such decomposition.

```lean
open Matrix
open scoped ComplexOrder

/-- Every linear map that exactly undoes evaporation sends some physical
(positive semidefinite) state to an unphysical one. -/
def Result (w : World) : Prop :=
  ∀ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
    (∀ ρ, R (w.evap ρ) = ρ) →
      ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ ¬ (R ρ).PosSemidef
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim is a fair reading of the Result. Here "physical decoding" is taken to mean a *positive* linear map. That is weaker than requiring complete positivity, so the claim, which rules out every such map, is if anything stronger. Asking R to recover all matrices adds nothing beyond recovering all density matrices, since density matrices span the matrix space and R is linear. One caveat: the Result says nothing whenever evap has no linear left inverse, which includes the witness `evapWorld`, since full depolarisation is not injective. So the statement only has content for invertible but non-unitary channels, such as partial depolarisation. The English acknowledges this, so it is not a mismatch, but the only witness in the file shows the Result only in this empty form.
- **From the wild part: no.** The formal Hypothesis keeps nothing of the black-hole physics. It only says that a positive, trace-preserving linear map sends some pure state to a mixed one, which is just "this channel is not purity-preserving". The Result then follows from standard facts about the cone of positive matrices. If a positive map has a positive inverse, it is an order automorphism of that cone, so it must send extreme rays (pure states) to extreme rays. The order-automorphism results of Schneider, Wigner-type theorems and Molnár go further and force the form ρ ↦ AρA† or its transpose. The CP version is the textbook exercise "a channel with a CPTP inverse is unitary" (Nielsen & Chuang; Nayak–Sen). The Lean proof's steps (Schur-complement splitting of a mixed σ, the face of a pure state being a single ray, then injectivity) are the standard extreme-ray argument. The idea that black holes destroy information does no work: any noisy channel, say a lossy optical fibre, satisfies the Hypothesis and gives the same Result. So the hypothesis enters only as the bare mathematical condition "maps some pure state to a mixed one", and the theorem is a special case of known irreversibility of non-unitary channels.
- **Novelty: known.** In the literature, exact inversion of a quantum channel is possible only for unitaries, and the inverse of the depolarising channel is explicitly noted to be not even positive. Extending this from CP to merely positive inverses is covered by the classical characterisation of order automorphisms of the positive-semidefinite cone. Searched: "quantum channel with positive inverse must be unitary; invertible quantum operation inverse only if unitary". Verdict: not worth keeping as a physics result. It restates known channel irreversibility with black-hole language attached.

Sources:
- [Nayak & Sen, Invertible quantum operations and perfect encryption of quantum states (quant-ph/0605041)](https://www.arxiv.org/abs/quant-ph/0605041)
- [Quasi-inversion of quantum and classical channels in finite dimensions (arXiv:2104.06062)](https://arxiv.org/pdf/2104.06062)
- [Quasi inversion of qubit channels (arXiv:1909.06118)](https://ar5iv.labs.arxiv.org/html/1909.06118)
- [nLab: unitary quantum channel](https://ncatlab.org/nlab/show/unitary+quantum+channels)
- [Reversible Quantum Processes and the SU(2)–SO(3) isomorphism (arXiv:2508.16691)](https://arxiv.org/html/2508.16691v1)
