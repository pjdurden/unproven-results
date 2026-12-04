# Information loss means evaporation cannot preserve squares of matrices

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [043-information-loss-means-evaporation-cannot-preserve-squares-o-try1.lean](043-information-loss-means-evaporation-cannot-preserve-squares-o-try1.lean)

## Result
Suppose evaporation turns some normalised pure state into a mixed state. Then the superscattering map `evap` does not preserve squares: there is a matrix ρ, a pure-state density matrix, with

  evap(ρ²) ≠ evap(ρ)².

In other words, `evap` is not a Jordan homomorphism of the matrix algebra. This rules out more than unitary conjugation ρ ↦ UρU†. It also rules out every algebra automorphism or anti-automorphism, such as the transpose ρ ↦ ρᵀ or antiunitary symmetries, because all of these preserve squares. So information loss breaks the algebraic structure of quantum states, not just unitarity.

## How it follows from the hypothesis
1. The hypothesis gives a vector ψ with ⟨ψ|ψ⟩ = 1 and `purity (evap P) < 1`, where P = |ψ⟩⟨ψ|.
2. (`pureState_idem`) Because ψ is normalised, P is idempotent. Entry by entry, (P·P)ᵢⱼ = Σₖ ψᵢ ψ̄ₖ ψₖ ψ̄ⱼ = ψᵢ ψ̄ⱼ ⟨ψ|ψ⟩ = Pᵢⱼ.
3. (`pureState_trace`) Tr P = Σᵢ ψᵢ ψ̄ᵢ = ⟨ψ|ψ⟩ = 1. Trace preservation then gives Tr(evap P) = 1.
4. Suppose `evap` preserved the square of P. Then evap(P)² = evap(P²) = evap(P), using step 2.
5. Then the purity Tr(evap(P)²) would equal Re Tr(evap P) = 1, which contradicts step 1. So ρ = P is a matrix whose square `evap` does not preserve.

## Why the hypothesis is needed
In `unitaryWorld` the evolution is the identity map, which preserves every product, so `Result` fails there. The identity channel preserves trace and positivity, so those two properties alone cannot force `evap` to break squares. Only the mixing of a pure state forces it.

```lean
/-- Evaporation fails to preserve squares: it is not a Jordan homomorphism
of the matrix algebra, so no automorphism or anti-automorphism implements it. -/
def Result (w : World) : Prop :=
  ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, w.evap (ρ * ρ) ≠ w.evap ρ * w.evap ρ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The English version claims more than the Lean `Result` does. It says the witness ρ is "a pure-state density matrix". `Result` only says that some matrix ρ has evap(ρ*ρ) ≠ evap ρ * evap ρ. It does not say ρ is pure, normalised or positive semidefinite. The proof happens to use P = |ψ⟩⟨ψ|, but that is not part of the statement. The English also adds interpretation that Lean does not formalise, such as "information loss breaks the algebraic structure of quantum states". The point about ruling out every automorphism or anti-automorphism is a correct consequence, but it is not proved. Calling `evap` "not a Jordan homomorphism" is fair, since failing to preserve one square is enough.

**FROM_WILD.** The derivation is a contrapositive that follows from the definitions. If evap(P²) = evap(P)² for an idempotent P with trace 1, then evap(P) is also idempotent and has trace 1. Its purity is then Re Tr(evap(P)²) = Re Tr(evap P) = 1. So "not purity-preserving on some pure state ⇒ not square-preserving on that state" is just the statement that maps preserving squares send idempotents to idempotents. Nothing about black holes, semiclassical gravity or Hawking's argument is used. The physics assumption only works as "∃ an idempotent whose image is not idempotent". Any trace-preserving map that mixes some pure state would give the same result, for example a decohering channel in a lab. The "Why the hypothesis is needed" section only shows that the identity map is a counterexample. That does not make the result depend on the wild part.

**NOVELTY.** This is standard operator algebra. By Choi's multiplicative-domain theorem, a channel restricted to the operators where it is multiplicative is a *-homomorphism. A unitary channel's multiplicative domain is the whole algebra. Wigner's and Kadison's theorems say that maps preserving the Jordan or projection structure come from automorphisms or anti-automorphisms. It is also textbook material that a channel which is a Jordan homomorphism sends pure states to pure states. A search found the multiplicative-domain literature and nothing presenting this as new. Verdict: discard. It is a correct restatement of linear algebra with a black-hole label on it.

Sources:
- [Multiplicative Properties of Quantum Channels (arXiv:1701.06205)](https://arxiv.org/pdf/1701.06205)
- [arXiv:0811.0947 (multiplicative domain / unitarily correctable codes)](https://www.arxiv.org/abs/0811.0947)
- [On period, cycles and fixed points of a quantum channel (arXiv:1905.00857)](https://arxiv.org/pdf/1905.00857)
- [Quantum Complementarity and Operator Structures (arXiv:1811.10425)](https://arxiv.org/pdf/1811.10425)
- [Hypothesis source, arXiv:1703.02140](https://arxiv.org/abs/1703.02140)
