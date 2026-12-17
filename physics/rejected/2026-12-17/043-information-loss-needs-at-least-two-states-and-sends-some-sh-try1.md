# Information loss needs at least two states and sends some sharp rank-one projector to a non-projector

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [043-information-loss-needs-at-least-two-states-and-sends-some-sh-try1.lean](043-information-loss-needs-at-least-two-states-and-sends-some-sh-try1.lean)

## Result
Suppose a black hole evaporates and sends some normalised pure state to a mixed one. Then two things follow.

1. **The asymptotic Hilbert space has dimension at least 2.** A world with one state or none cannot lose information, even if its dynamics is non-unitary.
2. **Some sharp yes/no question about the infalling matter has no sharp counterpart in the radiation.** There is an orthogonal rank-one projector `P`, with `P² = P`, `P† = P` and `Tr P = 1`, whose image `evap P` is not a projector, so `(evap P)² ≠ evap P`. So evaporation is not multiplicative, which means it is not an algebra homomorphism of the operator algebra. The projective-measurement structure of the infalling matter does not carry over to the outgoing radiation.

## How it follows from the hypothesis
1. Take the pure state `ψ` given by the hypothesis. It has `⟨ψ|ψ⟩ = 1` and `Tr((evap P)²) < 1`, where `P = |ψ⟩⟨ψ|`.
2. Normalisation gives three facts:
   - `P·P = ⟨ψ|ψ⟩ P = P` (lemma `pure_idem`)
   - `P† = P` (lemma `pure_herm`)
   - `Tr P = 1` (lemma `pure_trace`)
3. Trace preservation then gives `Tr(evap P) = 1`.
4. Dimension bound: suppose `n ≤ 1`. Then the index type `Fin n` has at most one element, so every matrix satisfies `Tr(M²) = (Tr M)²` (lemma `trace_sq_sub`). This gives `purity(evap P) = 1² = 1`, which contradicts step 1.
5. Unsharpness: suppose `(evap P)² = evap P`. Then `purity(evap P) = Re Tr(evap P) = 1`, which again contradicts step 1.

## Why the hypothesis is needed
The unitary world (`n = 1`, `evap = id`) satisfies every modelling axiom, but its dimension is 1, so the result fails there. Linearity, trace preservation and positivity alone therefore give neither the dimension bound nor the loss of sharpness. Both follow only from the fact that evaporation actually turns a pure state into a mixed one.

```lean
open Matrix

/-- Information loss forces a nontrivial state space, and some sharp
rank-one projector of the infalling matter is mapped to a non-projector. -/
def Result (w : World) : Prop :=
  2 ≤ w.n ∧
  ∃ P : Matrix (Fin w.n) (Fin w.n) ℂ,
    P * P = P ∧ Matrix.conjTranspose P = P ∧ P.trace = 1 ∧
      w.evap P * w.evap P ≠ w.evap P
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core of the English matches Result: n ≥ 2, and there is a P with P² = P, P† = P and Tr P = 1 (so P is a rank-one orthogonal projector) such that evap(P)² ≠ evap(P). The prose goes further than Result in two places.
  - It says "Some sharp yes/no question about the infalling matter has no sharp counterpart in the radiation." Result does not say this. It says only that evap(P) is not a projector. It does not rule out that some other projector on the output encodes the same question.
  - "The projective-measurement structure … does not carry over" is an interpretation added to the result.
  - "Not multiplicative / not an algebra homomorphism" is a correct corollary but is not stated in Result.
  Since the instructions say to answer NO when unsure, MATCH = NO.
- **FROM_WILD.** Both parts of Result just restate "a pure state is sent to a mixed state".
  - A trace-1 matrix with Tr(ρ²) < 1 cannot be idempotent, because an idempotent of trace 1 has purity 1. This is the definition of a mixed state rewritten.
  - In dimension ≤ 1, every trace-1 matrix has purity 1, so mixedness is impossible. This is a fact about 1×1 matrices.
  - Neither part uses the physics of black holes. It is only used through "purity < 1". The same argument works for any non-unitary channel, such as depolarising noise or a measurement that discards its outcome.
  - Positivity preservation is never used. Linearity is used only through trace preservation. The "why the hypothesis is needed" counterexample only shows that a 1-dimensional identity map is pure.
  - This is a special case of known mathematics, not a consequence that rests on the wild part of the hypothesis.
- **NOVELTY.** The result is standard multiplicative-domain theory for CP maps (Choi). A projection P is in the multiplicative domain exactly when Φ(P) is a projection, and on that domain the channel is a *-homomorphism. Unitary channels are exactly those whose multiplicative domain is everything. The search found this criterion and the related theory in several papers. Statements in that literature are mostly in the unital (Heisenberg) picture. Applying them to a trace-preserving map sending a pure state to a mixed one is my own immediate inference, not something a source states for that case.
- **Verdict:** not worth keeping. It is a tautology dressed as physics. A pure state going to a mixed state already says, by definition, that the image is not a projector, and dimension 1 cannot host a mixed state.

Searches: "quantum channel maps pure state to mixed state not a projector multiplicative domain unital channel homomorphism"
Sources:
- [arXiv 2211.11909 – Entanglement Breaking Rank via Complementary Channels and Multiplicative Domains](https://arxiv.org/pdf/2211.11909)
- [arXiv 1701.06205 – Multiplicative Properties of Quantum Channels](https://arxiv.org/abs/1701.06205v4)
- [arXiv 1710.00427 – Spectral Properties of Tensor Products of Channels](https://arxiv.org/pdf/1710.00427v2)
- [arXiv 1811.10425 – Quantum Complementarity and Operator Structures](https://arxiv.org/pdf/1811.10425)
- [arXiv 0811.0947](https://www.arxiv.org/abs/0811.0947)
- Hypothesis source: https://arxiv.org/abs/1703.02140
