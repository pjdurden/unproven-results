# If evaporation destroys information, it does not preserve the squares of observables

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [043-if-evaporation-destroys-information-it-does-not-preserve-the-try1.lean](043-if-evaporation-destroys-information-it-does-not-preserve-the-try1.lean)

## Result
Suppose some normalised pure state evaporates into a mixed state. Then there is a Hermitian matrix A, an observable, with

evap(A·A) ≠ evap(A)·evap(A).

So evaporation is not a Jordan homomorphism on observables: it does not respect the operation of squaring an observable. Every unitary symmetry ρ ↦ UρU† is a Jordan homomorphism. So is every antiunitary one, ρ ↦ Uρᵀ U†. The result therefore says that information loss rules out implementing the superscattering map by any such symmetry, with no assumption about its form.

## How it follows from the hypothesis
1. Take the normalised pure state ψ from the hypothesis, with Σᵢ ψ̄ᵢψᵢ = 1. The output evap(|ψ⟩⟨ψ|) has purity strictly below 1.
2. Let A = |ψ⟩⟨ψ|. A is Hermitian (`pure_herm`).
3. Because ψ is normalised, A is idempotent: A·A = |ψ⟩(⟨ψ|ψ⟩)⟨ψ| = A (`pure_idem`). Its trace is ⟨ψ|ψ⟩ = 1 (`pure_trace`).
4. Suppose evap(A·A) = evap(A)·evap(A). By step 3 the left side equals evap(A). Then Tr(evap(A)²) = Tr(evap(A)).
5. Trace preservation gives Tr(evap(A)) = Tr(A) = 1. So the purity of evap(A) equals 1.
6. This contradicts step 1. Hence evap(A·A) ≠ evap(A)·evap(A).

## Why the hypothesis is needed
In the unitary world, evaporation is the identity map, and the identity respects every product. So the Result fails there. The non-unitary content of the hypothesis is exactly what breaks multiplicativity on squares.

```lean
open Matrix

/-- Evaporation fails to preserve the square of some observable (Hermitian matrix):
it is not a Jordan homomorphism, so no unitary or antiunitary symmetry implements it. -/
def Result (w : World) : Prop :=
  ∃ A : Matrix (Fin w.n) (Fin w.n) ℂ, Aᴴ = A ∧ w.evap (A * A) ≠ w.evap A * w.evap A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline matches the Lean `Result`: there is a Hermitian A with evap(A·A) ≠ evap(A)·evap(A). The English then goes further. It says this "rules out implementing the superscattering map by any such symmetry, with no assumption about its form." That claim about unitary and antiunitary maps is never formalised. Nothing in Lean proves that conjugation by U, or ρ ↦ Uρᵀ U†, satisfies `Result`'s negation. The phrase "not a Jordan homomorphism" is also stronger than what is shown: one square fails on one specific A, a rank-1 projector. The English also suggests a general fact about observables. Following the rule "if unsure, NO", I mark it NO.
- **FROM_WILD.** The Result is a restatement of the Hypothesis. Take A = |ψ⟩⟨ψ|. This is a projector of trace 1. With trace preservation, "evap(P)² = evap(P)" implies "Tr(evap(P)²) = 1". So `Result` is just the contrapositive of "purity < 1" for the same ψ, weakened from a trace inequality to a matrix inequality. The hypothesis is used only to supply one instance. No physics of evaporation enters. The argument works for any trace-preserving linear map that sends some pure state to a mixed one, such as a depolarising channel, a measurement, or decoherence. "Black holes destroy information" adds nothing beyond "this channel is not unitary". The comparison with `unitaryWorld` only shows the hypothesis is non-vacuous, not that the result says anything new.
- **NOVELTY.** This is textbook material. A positive trace-preserving map that preserves pure states, or squares of observables, is a Jordan *-homomorphism. Wigner's and Kadison's theorems then make it unitary or antiunitary. The multiplicative-domain theory of quantum channels (Choi; Rahaman) says the same thing in general form: a non-unitary channel acts multiplicatively only on a restricted subalgebra. Hawking's 1976 superscattering paper already identifies $-matrix ≠ S⊗S† with loss of purity. Search used: "quantum channel multiplicative domain Jordan homomorphism unitary pure states purity preserving Wigner Kadison". It found [Multiplicative Properties of Quantum Channels (arXiv:1701.06205)](https://arxiv.org/abs/1701.06205) and [the same paper on ar5iv](https://ar5iv.arxiv.org/html/1701.06205). The second also notes that such maps act as *-homomorphisms only on their multiplicative domain. I found nothing claiming this as a new physics result, because there is nothing new in it.
- **Verdict:** Don't keep it. It's a trivial reformulation of "not unitary", proved by plugging in the given pure state, and its English overstates what Lean proves.

Sources:
- [Multiplicative Properties of Quantum Channels (arXiv:1701.06205)](https://arxiv.org/abs/1701.06205)
- [ar5iv version](https://ar5iv.arxiv.org/html/1701.06205)
