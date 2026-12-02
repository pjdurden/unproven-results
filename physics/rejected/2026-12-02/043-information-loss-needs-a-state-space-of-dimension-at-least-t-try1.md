# Information loss needs a state space of dimension at least two

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [043-information-loss-needs-a-state-space-of-dimension-at-least-t-try1.lean](043-information-loss-needs-a-state-space-of-dimension-at-least-t-try1.lean)

## Result
If a world's evaporation map turns some normalised pure state into a mixed one, its asymptotic Hilbert space has dimension at least 2. Put another way, a world with only one asymptotic state cannot lose information. Linearity and trace preservation alone force evaporation in such a world to keep every pure state pure.

## How it follows from the hypothesis
1. The hypothesis gives a vector ψ with ⟨ψ|ψ⟩ = 1 and purity(evap(|ψ⟩⟨ψ|)) < 1. Suppose the dimension n were below 2. Then n = 0 or n = 1.
2. Case n = 0: the inner product ⟨ψ|ψ⟩ is an empty sum, so it equals 0. That contradicts ⟨ψ|ψ⟩ = 1.
3. Case n = 1: normalisation gives ψ̄₀ψ₀ = 1, so the trace of |ψ⟩⟨ψ| is 1.
4. Trace preservation says the 1×1 output matrix evap(|ψ⟩⟨ψ|) also has trace 1. For a 1×1 matrix the trace is its only entry, so that entry is 1.
5. The purity of a 1×1 matrix is the real part of the square of its entry. Here that is 1, which contradicts purity < 1. So n ≥ 2.

## Why the hypothesis is needed
Without information loss, a one-dimensional world is perfectly consistent. `unitaryWorld`, with n = 1 and evaporation equal to the identity, satisfies every axiom of `World`, and the Result fails there because 2 ≤ 1 is false. The converse does not hold either: the identity map on a qubit has n = 2 and destroys no information.

```lean
/-- The asymptotic Hilbert space has dimension at least two. -/
def Result (w : World) : Prop := 2 ≤ w.n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English headline and its contrapositive ("a world with only one asymptotic state cannot lose information") say the same thing as `Result`, which is 2 ≤ n given the Hypothesis. The phrase "linearity and trace preservation alone" goes slightly beyond the Lean statement. It is a remark about the proof, it is true, and it doesn't make the claim stronger. Positivity preservation isn't even needed, since trace preservation is enough.
- **From wild.** The result follows from the modelling assumptions and basic linear algebra, not from information loss. On ℂ¹ there is exactly one normalised density matrix, [1]. Any trace-preserving linear map on 1×1 matrices is the identity, so it keeps purity at 1. For n = 0 there is no normalised vector at all. "Information loss implies n ≥ 2" is therefore just the trivial fact that a mixed state needs at least two dimensions. That holds for any non-pure state and any map whatsoever, Hawking or not. The Hypothesis is only used to supply a normalised state whose output is mixed. Its physics content (black holes, semiclassical vs. holographic arguments, the claim from Unruh–Wald arXiv:1703.02140) plays no role. Swap "evaporation" for any decoherence channel and the theorem doesn't change. It tells us nothing about black holes.
- **Novelty.** Searched "one-dimensional Hilbert space only quantum channel is identity trace-preserving map 1x1 density matrix pure". No source states the 1×1 case directly. Standard definitions of CPTP maps make it immediate: on a 1-dimensional system the only trace-preserving map is the identity and the only state is [1]. It counts as folklore or a textbook exercise, not a new result.
- **Verdict.** Not worth keeping. The result is a dimension-counting triviality that is trivially satisfied by the assumptions, with the physics hypothesis used only decoratively.

Sources:
- [Quantum channel – Wikipedia](https://en.wikipedia.org/wiki/Quantum_channel)
- [IBM Quantum Learning – quantum channel basics](https://quantum.cloud.ibm.com/learning/en/courses/general-formulation-of-quantum-information/quantum-channels/quantum-channel-basics)
- [Unruh & Wald, arXiv:1703.02140](https://arxiv.org/abs/1703.02140)
