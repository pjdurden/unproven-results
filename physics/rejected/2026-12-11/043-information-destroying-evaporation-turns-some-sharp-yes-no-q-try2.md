# Information-destroying evaporation turns some sharp yes/no question into an unsharp one

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [043-information-destroying-evaporation-turns-some-sharp-yes-no-q-try2.lean](043-information-destroying-evaporation-turns-some-sharp-yes-no-q-try2.lean)

## Result
Suppose a world's evaporation map loses information in Hawking's sense. Then some projector P (P² = P), which represents a sharp yes/no question about the infalling matter, is sent to an operator evap(P) that is not a projector: evap(P)² ≠ evap(P).

It follows that evap is not multiplicative: some A, B have evap(AB) ≠ evap(A) evap(B). The Lean proof includes this as `not_multiplicative`. Every unitary conjugation ρ ↦ UρU† preserves products, and so does every similarity transformation ρ ↦ SρS⁻¹. Hawking-type evaporation therefore cannot preserve the multiplication of operators at all, not merely fail to be unitary.

## How it follows from the hypothesis
1. The hypothesis gives a normalised ψ (ψ†ψ = 1) with purity(evap(|ψ⟩⟨ψ|)) < 1.
2. `pureState_idem`: because ψ is normalised, P = |ψ⟩⟨ψ| is idempotent. Entrywise, (PP)ᵢⱼ = ψᵢ (Σₖ ψ̄ₖψₖ) ψ̄ⱼ = ψᵢψ̄ⱼ.
3. `pureState_trace`: Tr P = Σᵢ ψᵢψ̄ᵢ = 1.
4. Suppose evap(P) were idempotent. Then Tr(evap(P)²) = Tr(evap(P)). Trace preservation makes this equal to Tr P = 1, so the purity is 1.
5. This contradicts step 1. So P is a projector whose image is not a projector, which is the Result.
6. Corollary: if evap preserved all products, then evap(P)² = evap(P²) = evap(P), which contradicts step 5.

## Why the hypothesis is needed
In `unitaryWorld` evap is the identity, so every projector maps to itself and the Result fails (`needs`). The result is also not just a matter of evap being non-trivial. Take the transpose map: it is linear, positive and trace-preserving, it does not preserve products, and it loses no information. It still sends every projector to a projector. What forces a projector to lose its sharpness is the hypothesis itself: a pure state ending up mixed.

```lean
/-- Some sharp yes/no observable (a projector) is mapped by evaporation to
an operator that is no longer a projector. -/
def Result (w : World) : Prop :=
  ∃ P : Matrix (Fin w.n) (Fin w.n) ℂ, P * P = P ∧ w.evap P * w.evap P ≠ w.evap P
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Lean `Result` says only one thing: there is some P with P² = P and evap(P)² ≠ evap(P). The English claims more than that:
  - It adds the corollary `not_multiplicative` and the sentence "Hawking-type evaporation cannot preserve the multiplication of operators at all."
  - It calls P "a sharp yes/no question (observable) about the infalling matter." That is a Heisenberg-picture reading. But `evap` is the Schrödinger-picture map on density matrices, and the P the proof uses is just the state |ψ⟩⟨ψ|. Nothing in the model says how observables evolve, so "a sharp question becomes unsharp" is a misreading of the formal object.
- **FROM_WILD fails.** The Result is the hypothesis restated in other words. A trace-1 positive semidefinite matrix is pure exactly when it is idempotent, which is the same as Tr ρ² = 1. The hypothesis says evap(|ψ⟩⟨ψ|) has purity < 1. Trace preservation fixes the trace at 1, so this is the same statement as "evap(|ψ⟩⟨ψ|) is not a projector." The proof (steps 2–5) just unfolds this textbook equivalence. Nothing about black holes is used beyond "some pure state goes to a mixed state."
  - The "why the hypothesis is needed" argument about the transpose only shows the Result is not implied by the modelling assumptions alone. It does not show the Result has content beyond the hypothesis.
  - The corollary is also known: positive trace-preserving maps that preserve products are unitary conjugations (or the transpose, i.e. antiunitary). So saying an impurity-creating channel is not multiplicative adds nothing.
- **NOVELTY: KNOWN.** That pure means idempotent means Tr ρ² = 1 is standard textbook material, for example [Lecture 3, UMD CMSC657](https://cs.umd.edu/class/fall2024/cmsc657/Lecture-3.pdf), ["Thinking Quantum" lectures](https://arxiv.org/pdf/1803.07098) and [Bertlmann T2 notes, ch. 9](https://homepage.univie.ac.at/reinhold.bertlmann/pdfs/T2_Skript_Ch_9corr.pdf). That channels are generally not multiplicative and that unitary conjugation is the multiplicative case is standard too. My search did not cover that half; it comes from general knowledge, for example Nielsen & Chuang.
- **Verdict: discard.** It is a renaming of the hypothesis using a textbook equivalence, and the English overstates it.
- Search: "density matrix pure iff idempotent ρ²=ρ, trace ρ² < 1 mixed; quantum channel multiplicative homomorphism unitary conjugation".
