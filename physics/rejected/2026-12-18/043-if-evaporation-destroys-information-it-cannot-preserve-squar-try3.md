# If evaporation destroys information, it cannot preserve squares of observables

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [043-if-evaporation-destroys-information-it-cannot-preserve-squar-try3.lean](043-if-evaporation-destroys-information-it-cannot-preserve-squar-try3.lean)

## Result
In any world where black-hole evaporation turns some pure state into a mixed state, the superscattering map `evap` is not a Jordan homomorphism. That means there is a Hermitian observable `X` with

`evap (X * X) ≠ evap X * evap X`.

A Jordan homomorphism preserves the squares of observables. In quantum mechanics, the evolutions that do this include unitary conjugation `ρ ↦ UρU†`, antiunitary maps such as transposition `ρ ↦ ρᵀ`, and their combinations. The result therefore rules out more than unitary evolution: it also rules out time-reversal-type symmetries and any other map that respects the algebraic relation "this observable is the square of that one". The witness is a sharp yes/no question about the infalling matter, the projector onto the pure state `ψ`. Evaporation turns it into an operator that is no longer a projector, so the question stops having a sharp answer.

## How it follows from the hypothesis
1. The hypothesis gives a unit vector `ψ` (`ψ†ψ = 1`) such that, with `P = |ψ⟩⟨ψ|`, the output `evap P` has purity `Tr((evap P)²) < 1`.
2. `P` is Hermitian (`pureState_isHermitian`).
3. `P` is idempotent: entrywise, `(P·P)ᵢⱼ = ψᵢ ψ̄ⱼ Σₖ ψ̄ₖψₖ = ψᵢ ψ̄ⱼ`, using the normalisation (`pureState_mul_self`).
4. `Tr P = Σₖ ψₖψ̄ₖ = 1` (`pureState_trace`). Since evaporation preserves trace, `Tr(evap P) = 1`.
5. Suppose `evap` preserved squares of Hermitian matrices. Applying this to `P` and using step 3 gives `evap P = evap(P·P) = evap P · evap P`.
6. Then `purity(evap P) = Re Tr(evap P · evap P) = Re Tr(evap P) = 1` by step 4. This contradicts step 1.

## Why the hypothesis is needed
Look at the qubit world where evaporation is the identity map. It satisfies linearity, trace preservation and positivity, and it preserves every square, so the Result fails there. This means the Result is not a consequence of the modelling assumptions alone. It needs a pure state that evaporation turns into a mixed one.

The converse is false. The map `ρ ↦ Tr(ρ)|0⟩⟨0|` sends every pure state to a pure state, so it destroys no purity. Yet it fails to preserve squares, because `Tr(ρ²) ≠ Tr(ρ)²` for a rank-two projector `ρ`. No `reverse` theorem is claimed.

```lean
open Matrix
open scoped ComplexOrder

/-- `f` respects squaring of observables: it is a Jordan homomorphism on
Hermitian matrices, as unitary and antiunitary evolutions are. -/
def JordanMap {n : ℕ} (f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℂ, X.IsHermitian → f (X * X) = f X * f X

/-- Evaporation does not preserve the square of every observable. -/
def Result (w : World) : Prop := ¬ JordanMap w.evap
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result (`¬ JordanMap w.evap`): there is some Hermitian X with evap(X·X) ≠ evap X · evap X. The extra remarks also hold up. Conjugation by a unitary and transposition are both complex-linear Jordan maps, so ruling out Jordan maps rules them out too. In the "converse is false" example, ρ ↦ Tr(ρ)|0⟩⟨0| sends the rank-two projector to 2|0⟩⟨0|, whose square is 4|0⟩⟨0|, so that example is right. Two small slips, neither affecting the match: the English calls the identity world a "qubit" world, but in Lean it is n=1. And "the question stops having a sharp answer" is interpretation, not part of Result.
- **From the wild part.** No. The whole proof rests on one well-known fact: a trace-preserving Jordan map sends a trace-1 Hermitian idempotent (a pure state) to a trace-1 idempotent, which has purity 1. So "Jordan ⇒ preserves purity" is elementary algebra. Taking the contrapositive, Hypothesis ("some pure state goes to a mixed state") gives Result ("not Jordan") almost immediately. Result is really the Hypothesis restated with one standard lemma.
  - Nothing about black holes is used. The same holds for any channel that loses purity, such as a decohering channel or the depolarising channel used as the witness.
  - The physics content (Hawking's non-factorisable superscattering operator) is untouched. The theorem says only that a non-unitary channel is not a unitary or antiunitary symmetry, which is a tautology in quantum information.
- **Novelty.** Known. That symmetries of quantum states (Wigner, Kadison and Jordan symmetries) are exactly the maps implemented by a unitary or antiunitary operator, and that these preserve pure states, goes back to Wigner, Kadison (1965) and Shultz (1982). It is textbook material.
  - Search: "Jordan homomorphism trace preserving positive map preserves pure states projections unitary or antiunitary Kadison".
  - Relevant sources: [Wigner's theorem via positive maps (0904.4589)](https://ar5iv.arxiv.org/html/0904.4589), [Wigner, Kadison and Jordan symmetries (1911.06635)](https://ar5iv.arxiv.org/html/1911.06635), [Labuschagne on maps that preserve pure states (math/0409011)](https://arxiv.org/pdf/math/0409011), and [Palmer on Jordan *-homomorphisms, PJM 1975](https://msp.org/pjm/1975/58-1/pjm-v58-n1-p16-s.pdf).
  - This exact contrapositive is too elementary to have its own reference.
- **Verdict.** Not worth keeping. It is a correct but trivial corollary that only decorates the hypothesis.
