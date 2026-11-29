# Information loss needs at least two asymptotic states and breaks the product structure of observables

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [043-information-loss-needs-at-least-two-asymptotic-states-and-br-try1.lean](043-information-loss-needs-at-least-two-asymptotic-states-and-br-try1.lean)

## Result

Suppose a black hole destroys information in this model: some normalised pure state comes out mixed. Then two things follow.

1. The asymptotic Hilbert space has dimension at least 2.
2. The superscattering map `evap` does not respect matrix products: there are operators `A` and `B` with `evap(A B) ≠ evap(A) evap(B)`.

So the evaporation map cannot be an algebra homomorphism of operators. Unitary conjugation `ρ ↦ UρU†` is such a homomorphism, and so is any *-automorphism. Physically, the map breaks how operators compose, not only the purity of one state. Part 1 also says that information loss is impossible with only one asymptotic state, because there every trace-preserving map is the identity.

## How it follows from the hypothesis

1. For a pure state `P = |ψ⟩⟨ψ|`, we have `P·P = (ψ†ψ)·P` and `Tr P = ψ†ψ` (lemmas `pureState_mul_self`, `trace_pureState`). If `ψ` is normalised, `P` is idempotent with trace 1.
2. Suppose `evap` were multiplicative. Then `σ := evap(P)` satisfies `σ·σ = evap(P·P) = evap(P) = σ`.
3. Trace preservation gives `Tr σ = Tr P = 1`. So `purity σ = Re Tr(σ²) = Re Tr σ = 1`, which contradicts the hypothesis `purity σ < 1`. Hence `evap(P·P) ≠ evap(P)·evap(P)`.
4. Dimension: if `n = 0`, the norm `ψ†ψ` is an empty sum, so it equals 0, which contradicts normalisation. If `n = 1`, all indices are equal, so `Tr σ = σ₀₀` and `Tr(σ²) = σ₀₀²`. Trace preservation forces `σ₀₀ = 1`, so `purity σ = 1`, again a contradiction. Hence `n ≥ 2`.

## Why the hypothesis is needed

Take the identity map on qubit density matrices (`n = 2`). It is linear, preserves trace and preserves positivity, so it is a valid `World`, and it has `n ≥ 2`. But it is multiplicative, so `Result` fails there. Being a valid trace-preserving, positivity-preserving map is therefore not enough to break the product structure. The loss of purity is what breaks it.

```lean
/-- Information loss forces at least two asymptotic states, and the
superscattering map fails to respect operator products. -/
def Result (w : World) : Prop :=
  2 ≤ w.n ∧ ∃ A B : Matrix (Fin w.n) (Fin w.n) ℂ, w.evap (A * B) ≠ w.evap A * w.evap B
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The heading says the result "breaks the product structure of observables." In the Lean, `evap` acts on density matrices (states, the Schrödinger picture). The result only says the state map is not multiplicative on all matrices. Product structure of observables is a Heisenberg-picture statement, about the dual map, and it is a different claim. The prose also says "every trace-preserving map is the identity" when n = 1. That is true but is not part of `Result`. The English goes beyond what `Result` says, so this is NO.
- **FROM_WILD.** The "wild" physics, that black holes destroy information, enters only as a generic property of a finite-dimensional channel: some pure state is sent to a mixed state. The result follows from linear algebra:
  - If the map is multiplicative, it sends the idempotent P = |ψ⟩⟨ψ| to an idempotent σ. Trace preservation gives Tr σ = 1, so purity(σ) = 1.
  - So any map that sends a pure state to a mixed one is not multiplicative.
  - n ≥ 2 holds because when n ≤ 1 every normalised state is trivially pure.

  This is the contrapositive of "algebra homomorphisms send projections to projections" plus trace preservation. Nothing about black holes, evaporation, semiclassical gravity or holography is used. Any decoherence or noise channel gives the same result. The hypothesis does real work only as the abstract property "fails to preserve purity," which is a special case of standard channel theory.
- **NOVELTY.** This is standard multiplicative-domain theory for CP and trace-preserving maps (Choi 1974). If a rank-one projection lies in the multiplicative domain, its image is a projection of the same rank, so it is pure. It is textbook-level and well known in physics too: a *-automorphism of M_n is unitary conjugation, so non-unitary evolution cannot be a homomorphism.
  - Search: "multiplicative domain quantum channel trace preserving maps purity projection homomorphism Choi".
- **Verdict:** not worth keeping. The result is trivial, known, and unrelated to black-hole physics.

Sources:
- [arXiv 2603.28582 – Discriminating idempotent quantum channels (projections in the MD map to projections of the same rank)](https://arxiv.org/pdf/2603.28582)
- [arXiv 1808.04677 – Matrix N-dilations of quantum channels (Choi's multiplicative domain theorem)](https://arxiv.org/pdf/1808.04677)
- [arXiv 1701.06205 – Multiplicative Properties of Quantum Channels](https://arxiv.org/pdf/1701.06205)
- [arXiv 0811.0947 – trace preservation as unitality of the dual map](https://www.arxiv.org/pdf/0811.0947)
- [arXiv 1710.00427 – definition of the multiplicative domain](https://arxiv.org/pdf/1710.00427v2)
