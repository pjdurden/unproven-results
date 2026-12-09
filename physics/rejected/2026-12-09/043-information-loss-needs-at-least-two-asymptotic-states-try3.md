# Information loss needs at least two asymptotic states

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [043-information-loss-needs-at-least-two-asymptotic-states-try3.lean](043-information-loss-needs-at-least-two-asymptotic-states-try3.lean)

## Result
If evaporation sends some normalised pure state to a mixed state, the asymptotic Hilbert space has dimension at least 2. Put another way, a black hole whose outside world has only one quantum state, or none, cannot destroy information. In those dimensions, probability conservation and linearity alone force evaporation to be the identity, which keeps every pure state pure.

## How it follows from the hypothesis
1. The hypothesis gives a vector ψ with ⟨ψ|ψ⟩ = 1 and purity(evap(|ψ⟩⟨ψ|)) < 1.
2. Suppose instead that n ≤ 1. Then n = 0 or n = 1.
3. If n = 0, then ⟨ψ|ψ⟩ is an empty sum, so it equals 0. That contradicts ⟨ψ|ψ⟩ = 1.
4. If n = 1, every matrix is a single entry, and that entry is its trace. Trace preservation gives (evap ρ)₀₀ = Tr(evap ρ) = Tr ρ = ρ₀₀. So evap is the identity map (lemma `evap_eq_self_one`).
5. So evap(|ψ⟩⟨ψ|) = |ψ⟩⟨ψ|, and in dimension 1 a normalised pure state has purity exactly 1 (`purity_one`). This contradicts purity < 1 (lemma `small_dim_pure`).
6. So n ≥ 2.

## Why the hypothesis is needed
In `unitaryWorld` the dimension is 1 and evolution is the identity, so the Result fails there (`needs`). World structures of dimension 0 or 1 exist and satisfy every modelling axiom: linearity, trace preservation and positivity. So the axioms alone do not force n ≥ 2. The bound comes only from the claim that some pure state ends up mixed.

```lean
open Matrix
open scoped ComplexOrder

/-- The asymptotic Hilbert space has at least two independent states. -/
def Result (w : World) : Prop := 2 ≤ w.n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The headline claim ("information loss needs at least two asymptotic states", dimension ≥ 2) is exactly `Result`, which is `2 ≤ w.n`. The extra sentence saying that in dimension ≤ 1 evolution is forced to be the identity describes how the proof works. It doesn't add anything to what is claimed, so I'll pass it.

**From the wild part.** No. The Result never touches the wild physics (Hawking's non-unitarity, the semiclassical arguments, the clash with holography). It only uses the hypothesis as "some normalised state goes to an output with purity below 1". That property alone forces n ≥ 2 for reasons that have nothing to do with black holes:
- n = 0: no normalised vector exists.
- n = 1: the only density matrix is [1], which is pure. Any trace-preserving linear map on 1×1 matrices is the identity.

So the Result says only that mixed states need at least a 2-dimensional Hilbert space, which is textbook. The smallest possible purity in dimension n is 1/n, so it equals 1 when n = 1. Any non-unitary channel at all would give the same bound: decoherence, a measurement, a depolarising channel. The black-hole story plays no part. The hypothesis is used as a bare "a mixed output exists" condition, which is the decorative or instantiated use the rubric excludes. The "Why the hypothesis is needed" section only shows that the modelling axioms don't force n ≥ 2 on their own. That's true, but trivially so (take n = 1 with the identity map), and it doesn't make the result physically meaningful. The proof also never uses positivity preservation.

**Novelty.** This is standard material: in a 1-dimensional space every density matrix is pure, mixed states need dimension ≥ 2, and minimum purity is 1/n. Search: "one-dimensional Hilbert space every density matrix is pure … mixed states require dimension at least 2". The search didn't turn up a source for the claim that every trace-preserving map in dimension 1 is the identity, but that's immediate from linearity on a 1-dimensional space.

**Verdict:** Not worth keeping. It's a true statement about 1×1 matrices that has been given a black-hole name.

Sources:
- [Purity (quantum mechanics), Wikipedia](https://en.wikipedia.org/wiki/Purity_(quantum_mechanics))
- [Density matrix, Wikipedia](https://en.wikipedia.org/wiki/Density_matrix)
- [Pure and mixed states, arXiv:1909.06232](https://arxiv.org/pdf/1909.06232)
- [Durham QI notes: density matrix](https://www.maths.dur.ac.uk/users/kasper.peeters/qcomp/2023/density_matrix.html)
- [Unruh & Wald, arXiv:1703.02140](https://arxiv.org/abs/1703.02140)
