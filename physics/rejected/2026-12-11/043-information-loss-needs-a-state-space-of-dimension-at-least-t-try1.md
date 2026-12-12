# Information loss needs a state space of dimension at least two

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [043-information-loss-needs-a-state-space-of-dimension-at-least-t-try1.lean](043-information-loss-needs-a-state-space-of-dimension-at-least-t-try1.lean)

## Result
In any world where evaporation turns some normalised pure state into a mixed state, the asymptotic Hilbert space has dimension at least 2. So a black hole that destroys information has to have at least two distinguishable asymptotic states, at least a qubit's worth of room. Information loss cannot happen in a zero- or one-dimensional state space.

## How it follows from the hypothesis
1. The hypothesis gives a vector ψ with ψ†ψ = 1 and purity(evap(|ψ⟩⟨ψ|)) < 1. The rest of the argument is a general lemma `key`, stated for any dimension n, any linear map evap that preserves trace, and any such ψ.
2. Suppose n < 2. Then n = 0 or n = 1.
3. Case n = 0: the sum ψ†ψ = Σᵢ ψᵢ* ψᵢ runs over no indices, so it is 0. That contradicts ψ†ψ = 1.
4. Case n = 1: a 1×1 matrix is its own single entry, so its trace is that entry. Trace preservation then says evap(ρ)₀₀ = ρ₀₀ for every ρ, which means evap is the identity map. So evap(|ψ⟩⟨ψ|) = |ψ⟩⟨ψ|.
5. The frozen lemma `purity_one` says a normalised pure state in dimension 1 has purity exactly 1. So the output purity is 1, which contradicts purity < 1.
6. Both cases are impossible, so 2 ≤ n.

## Why the hypothesis is needed
The one-dimensional world `unitaryWorld` (n = 1, evap = identity) is a valid World: it is linear, preserves trace and preserves positivity. Its dimension is 1, so the Result fails there. Without information loss, nothing forces the state space to be bigger than one dimension.

```lean
/-- The asymptotic Hilbert space has at least two distinguishable states. -/
def Result (w : World) : Prop := 2 ≤ w.n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Reject: the result is true but has no physics content.

- **MATCH.** The English claim ("an information-destroying world has dimension at least 2; a 0- or 1-dimensional state space can't lose information") says the same thing as `Result w := 2 ≤ w.n`. "Two distinguishable states" just means dimension at least 2. It doesn't claim more than that.
- **FROM_WILD.** The proof never uses the wild part, information loss. It only uses the fact that a mixed state exists in the space at all. In dimension 0 there are no normalised vectors. In dimension 1 the only density matrix is the scalar 1, which is pure, and any trace-preserving linear map on 1×1 matrices is the identity. So the result follows from the bookkeeping (a normalised ψ and purity < 1 on an n×n matrix) plus basic linear algebra. "Not every state is pure" already forces n ≥ 2, whether or not anything is unitary or there is a black hole. Hawking's non-unitarity, the semiclassical-versus-holography debate and the Unruh–Wald argument play no part. The hypothesis is used as a stand-in, not for its content. The "Why the hypothesis is needed" witness (`unitaryWorld`, n = 1) only shows that a 1-dimensional world exists. It says nothing about black holes.
- **NOVELTY.** This is textbook. A rank-1 density matrix is pure and a mixed one has rank > 1, so a mixed state needs a space of dimension at least 2. Every trace-preserving map on ℂ¹ is trivial. My search turned up nothing stating this as a result, because it's too elementary for anyone to write up. Sources for the standard facts:
  - [Physical transformations between quantum states (arXiv:1203.5547)](https://arxiv.org/pdf/1203.5547)
  - [Quantum operation (Wikipedia)](https://en.wikipedia.org/wiki/Quantum_operation)
  - [nLab: quantum channel](https://ncatlab.org/nlab/show/quantum+channel)
  - Hypothesis source: https://arxiv.org/abs/1703.02140
