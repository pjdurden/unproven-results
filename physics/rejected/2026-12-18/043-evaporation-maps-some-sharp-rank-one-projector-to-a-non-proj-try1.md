# Evaporation maps some sharp rank-one projector to a non-projector

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [043-evaporation-maps-some-sharp-rank-one-projector-to-a-non-proj-try1.lean](043-evaporation-maps-some-sharp-rank-one-projector-to-a-non-proj-try1.lean)

## Result
In any world where black holes destroy information, there is a matrix P that is a Hermitian idempotent with trace 1 (a sharp yes/no question with a single "yes" state) such that `evap P` is not idempotent. So the evaporation map does not send projectors to projectors. As a consequence it is not multiplicative (`evap(P·P) ≠ evap P · evap P`), which means it is not an algebra automorphism of the observables. Every unitary conjugation `ρ ↦ UρU†` is such an automorphism, so no Heisenberg-picture description of the process by an automorphism can exist.

## How it follows from the hypothesis
1. The hypothesis gives a normalised ψ (`ψ†ψ = 1`) with `purity (evap |ψ⟩⟨ψ|) < 1`.
2. `|ψ⟩⟨ψ|` is idempotent. Entrywise, `(|ψ⟩⟨ψ|)² = |ψ⟩⟨ψ| · (ψ†ψ) = |ψ⟩⟨ψ|` (lemma `pureState_idem`).
3. `|ψ⟩⟨ψ|` is Hermitian (lemma `pureState_herm`), and its trace is `ψ†ψ = 1` (lemma `pureState_trace`).
4. Suppose σ := `evap |ψ⟩⟨ψ|` were idempotent. Then `Tr(σ²) = Tr σ`. Trace preservation gives `Tr σ = Tr |ψ⟩⟨ψ| = 1`, so `purity σ = 1`.
5. That contradicts step 1. So P = `|ψ⟩⟨ψ|` is the required projector.

## Why the hypothesis is needed
In the unitary world (`evap = id`), every idempotent P is mapped to itself, which is still idempotent. So Result fails there. Linearity, trace preservation and positivity alone therefore cannot produce the result. It holds only because some pure state loses purity.

```lean
open Matrix

def Result (w : World) : Prop :=
  ∃ P : Matrix (Fin w.n) (Fin w.n) ℂ, P * P = P ∧ Pᴴ = P ∧ P.trace = 1 ∧
    w.evap P * w.evap P ≠ w.evap P
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal Result says only this: there is a P with P² = P, Pᴴ = P and Tr P = 1, and evap(P)² ≠ evap(P). The headline "a sharp rank-one projector goes to a non-projector" matches that exactly, since a Hermitian idempotent with trace 1 has rank one. The English then claims more than the Result. It says the map is not an algebra automorphism and that "no Heisenberg-picture description of the process by an automorphism can exist." Neither statement is in Result, and Lean proved neither. The Heisenberg claim also mixes pictures: evap is a Schrödinger-picture map on states, and whether its dual is an automorphism is a separate statement that is never formalised. The non-multiplicativity line, evap(P·P) ≠ evap P·evap P, is just the Result rewritten using P·P = P. Because the write-up adds unproved claims, the answer is NO.
- **FROM_WILD.** The Result says the same thing as the Hypothesis in other words. Purity(σ) is Tr σ². When σ = evap(|ψ⟩⟨ψ|) has trace 1 (by trace preservation), "σ is idempotent" is the same as "σ is a rank-one projector," which is the same as "Tr σ² = 1." For the reverse direction, positivity preservation means σ is positive semidefinite with trace 1, so Tr σ² ≤ 1, with equality exactly when σ is a rank-one projector. So "maps some normalised pure state to a non-pure state" and "maps some rank-one projector to a non-idempotent" are equivalent given the modelling axioms. The proof is just the contrapositive of "projector with trace 1 has purity 1." No physics from the information-loss claim is used beyond "some pure state goes to a mixed state," which is the Hypothesis itself. The "why the hypothesis is needed" check (the result fails in the unitary world) shows only that the two statements are equivalent, not that anything was derived from the hypothesis.
- **NOVELTY.** It is standard quantum-channel theory that unitary and isometric channels send pure states to pure states (rank-one projectors to rank-one projectors), and that a channel that turns some pure state mixed is not unitary. Hawking's 1976 "superscattering" paper and Unruh & Wald (arXiv:1703.02140) state the information-loss claim as exactly this pure→mixed, non-unitary evolution. My search turned up the isometric-channel statement. It did not turn up a clean source for the full "pure-to-pure only if isometric" converse, but nothing beyond the easy direction is needed here. The rewording as "projectors go to non-projectors" is textbook material.
- **Verdict:** do not keep. It is a definitional restatement of the hypothesis, and the English oversells it with claims about automorphisms and the Heisenberg picture.

Sources:
- [Unruh & Wald, Information loss (arXiv:1703.02140)](https://arxiv.org/abs/1703.02140)
- [Degradable Quantum Channels Using Pure to Product of Pure States Isometries (arXiv:1511.05532)](https://arxiv.org/pdf/1511.05532)
- [An Invitation to Quantum Channels (arXiv:1902.00909)](https://arxiv.org/pdf/1902.00909)
- [Dynamical Aspects of Information Storage in Quantum-Mechanical Systems (quant-ph/0207162)](https://arxiv.org/pdf/quant-ph/0207162)
