# If black holes destroy information, evaporation cannot preserve squares of observables

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [043-if-black-holes-destroy-information-evaporation-cannot-preser-try2.lean](043-if-black-holes-destroy-information-evaporation-cannot-preser-try2.lean)

## Result
Take a world where black holes destroy information. Then its evaporation map is not a Jordan homomorphism. Some Hermitian matrix A satisfies

evap(A·A) ≠ evap(A)·evap(A).

Unitary evolution ρ ↦ UρU† keeps the whole algebraic structure of operators: it preserves products, and in particular it sends the square of an operator to the square of its image. So if information is lost, evaporation cannot carry the algebra of observables across intact. It must break the operation of squaring, even for some self-adjoint operator.

## How it follows from the hypothesis
1. The hypothesis gives a normalised ψ (ψ†ψ = 1) with purity(evap(P)) < 1, where P = |ψ⟩⟨ψ|.
2. P is Hermitian: entrywise, conj(ψ_j · conj ψ_i) = ψ_i · conj ψ_j (lemma `pureState_herm`).
3. P is idempotent, P·P = P. Entry (i,j) of P·P is Σ_k ψ_i ψ̄_k ψ_k ψ̄_j = ψ_i ψ̄_j (Σ_k ψ̄_k ψ_k) = ψ_i ψ̄_j, using normalisation (lemma `pureState_idem`).
4. Tr P = Σ_i ψ_i ψ̄_i = 1 (lemma `pureState_trace`).
5. Suppose evap preserved squares of all Hermitian matrices. Apply this to P and use step 3: evap(P)·evap(P) = evap(P·P) = evap(P).
6. So purity(evap P) = Re Tr(evap P · evap P) = Re Tr(evap P). Trace preservation turns this into Re Tr P, which is 1 by step 4.
7. This contradicts purity(evap P) < 1 from step 1. So some Hermitian A breaks the square-preserving property.

## Why the hypothesis is needed
In `unitaryWorld` the evolution is the identity map. The identity preserves every product, so evap(A·A) = evap(A)·evap(A) holds for every A and Result fails there. Linearity, trace preservation and positivity preservation are therefore not enough on their own to break the algebra of observables. What breaks it is the pure-to-mixed transition: the image of a pure state becomes a non-idempotent density matrix.

```lean
open Matrix
open scoped ComplexOrder

/-- The evaporation map fails to preserve the square of some observable
(Hermitian matrix): it is not a Jordan homomorphism, unlike unitary evolution. -/
def Result (w : World) : Prop :=
  ¬ ∀ A : Matrix (Fin w.n) (Fin w.n) ℂ, A.IsHermitian →
      w.evap (A * A) = w.evap A * w.evap A
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` states that some Hermitian A has evap(A·A) ≠ evap(A)·evap(A). The English headline says the same thing. The surrounding remarks about unitary maps preserving products are commentary, not extra claims. One small problem: "not a Jordan homomorphism" is a little loose, because `Result` only tests Hermitian A, not every A. For self-adjoint elements that is the standard meaning, so I accept it.
- **FROM_WILD fails on three counts.**
  1. **The step is standard mathematics.** A linear map that keeps squares of self-adjoint elements is a Jordan homomorphism, and every Jordan homomorphism sends idempotents to idempotents. A trace-1 projection has purity 1. So any trace-preserving Jordan map keeps pure states pure, and `Result` is just the contrapositive. The proof uses no physics about black holes. It only applies the hypothesis to one ψ and observes that the image of P = |ψ⟩⟨ψ| is not idempotent. That is a decorative, one-instance use.
  2. **`Result` is strictly weaker than the hypothesis and does not need it.** Take ρ ↦ Tr(ρ)|0⟩⟨0|. It is linear, preserves trace and positivity, and sends every pure state to a pure state, so the hypothesis fails for it. `Result` still holds: evap(I·I) = 2|0⟩⟨0|, but evap(I)² = 4|0⟩⟨0|. The "Why the hypothesis is needed" section only shows that `Result` fails in one world (the identity map). It never shows that `Result` depends on information loss.
  3. **It adds nothing to what the hypothesis already says.** The English hypothesis already claims that evolution is not unitary. "Not a Jordan map" is a weaker way of saying that. The physics content, "the algebra of observables isn't carried across intact," is the same pure→mixed statement in algebraic wording.
- **NOVELTY: known.** This is textbook material. By Kadison and Wigner, the Jordan *-automorphisms of B(H) are exactly conjugation by a unitary or antiunitary, and Jordan homomorphisms preserve projections. Results on linear maps that preserve pure states, such as Labuschagne's generalisation of Wigner's theorem, cover the same ground. My one search found this framework. It did not find this exact phrasing applied to black holes, but the mathematics is clearly known.
- **Verdict: not worth keeping.** It is a trivial contrapositive of a standard fact and is not specific to black-hole information loss.

Sources:
- [Labuschagne, pure-state-preserving maps / Wigner generalisation (arXiv math/0409011)](https://arxiv.org/pdf/math/0409011)
- [(No) Wigner Theorem for C*-algebras (arXiv 1911.06635)](https://arxiv.org/pdf/1911.06635)
- [Wigner's Theorem (arXiv 0904.4589)](https://ar5iv.arxiv.org/html/0904.4589)
- [Symmetry witnesses (arXiv 1703.05546)](https://ar5iv.arxiv.org/html/1703.05546)
