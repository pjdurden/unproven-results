# Information loss sends some sharp yes/no question to an unsharp one

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [043-information-loss-sends-some-sharp-yes-no-question-to-an-unsh-try1.lean](043-information-loss-sends-some-sharp-yes-no-question-to-an-unsh-try1.lean)

## Result
Suppose evaporation destroys information. Then some projection P (P² = P, a sharp yes/no observable or a pure-state preparation) is sent by the evaporation map to something that is not a projection: evap(P)·evap(P) ≠ evap(P). So the superscattering map does not preserve products and cannot be a homomorphism of the matrix algebra. Every unitary conjugation ρ ↦ UρU† is such a homomorphism.

## How it follows from the hypothesis
1. The hypothesis gives a normalised ψ (ψ†ψ = 1) with purity(evap(|ψ⟩⟨ψ|)) < 1. Set P = |ψ⟩⟨ψ|.
2. P is a projection. Entrywise, (P·P)ᵢⱼ = Σₖ ψᵢ ψ̄ₖ ψₖ ψ̄ⱼ = ψᵢ (Σₖ ψ̄ₖψₖ) ψ̄ⱼ = ψᵢ ψ̄ⱼ, using normalisation.
3. Tr P = Σₖ ψₖ ψ̄ₖ = 1, again from normalisation.
4. Suppose evap(P) were idempotent. Then purity(evap P) = Re Tr(evap P · evap P) = Re Tr(evap P). Trace preservation turns this into Re Tr P = 1.
5. That contradicts purity < 1 from step 1. So evap(P) is not idempotent.

## Why the hypothesis is needed
In `unitaryWorld` the evaporation map is the identity, so every projection is sent to itself and Result fails there. Some projection has to be blurred only because information is lost.

```lean
/-- Evaporation sends some projection (sharp state or yes/no question) to a non-projection. -/
def Result (w : World) : Prop :=
  ∃ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ * ρ = ρ ∧ w.evap ρ * w.evap ρ ≠ w.evap ρ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** In Lean, Result only says that some idempotent matrix ρ has an image evap ρ that is not idempotent. The English claims three things Result does not:
  - It calls P a "sharp yes/no question" (an observable) whose image becomes "unsharp". But `evap` is a map on states (the Schrödinger picture). What it does to observables would be described by its adjoint (the Heisenberg picture), and the formal statement says nothing about that.
  - It says the map "cannot be a homomorphism of the matrix algebra".
  - It says "every unitary conjugation is such a homomorphism".

  These may well be true, but none of them is in Result. So the English says more than the formal statement.
- **From the wild part.** Result is the hypothesis said again in other words. For a normalised ψ, P = |ψ⟩⟨ψ| is a projection with trace 1. Trace preservation keeps Tr(evap P) = 1. A trace-1 matrix that was idempotent would have purity Re Tr(ρ²) = Re Tr ρ = 1. So purity < 1 is the same as "not idempotent" at that rank-one projection. The argument uses no physics beyond the modelling assumptions (linearity and trace preservation), and it never uses positivity. The witness given for "why the hypothesis is needed" is the identity map in dimension 1, which is trivial and shows nothing beyond the hypothesis itself.
- **Novelty.** "Pure state goes to a mixed state" means "a rank-one projector goes to a non-projector". And a trace-preserving channel that preserves products is a *-homomorphism, which in finite dimensions makes it unitary conjugation. Both are textbook facts about quantum channels. They are implicit in every treatment of Hawking's superscattering operator (the map on density matrices that replaces the S-matrix). The search found background on superscattering but no paper presenting this as a result, because it is standard.
- **Verdict:** don't keep it. It is a definitional restatement, and the English oversells it.
- **Sources:** [arXiv:hep-th/9305040](https://arxiv.org/pdf/hep-th/9305040), [arXiv:2411.03125](https://arxiv.org/pdf/2411.03125), [arXiv:gr-qc/0409112](https://arxiv.org/pdf/gr-qc/0409112), [arXiv:hep-th/9401109](https://arxiv.org/abs/hep-th/9401109), [arXiv:1705.03541](https://arxiv.org/pdf/1705.03541)
