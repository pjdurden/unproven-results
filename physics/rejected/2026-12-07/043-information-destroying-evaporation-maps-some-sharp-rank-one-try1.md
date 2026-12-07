# Information-destroying evaporation maps some sharp rank-one projector to an operator that is not a projector

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [043-information-destroying-evaporation-maps-some-sharp-rank-one-try1.lean](043-information-destroying-evaporation-maps-some-sharp-rank-one-try1.lean)

## Result
Take any world where the hypothesis holds. There is a Hermitian, idempotent operator P with trace 1 such that evap(P) is not idempotent. Such a P is a rank-one orthogonal projector, which is a sharp yes/no question about the infalling matter. So the superscattering map does not preserve products, even on a single sharp projector. Unitary conjugation does preserve products, because U P U† U P U† = U P U†. The dynamics therefore cannot act as an algebra map on observables, and one pure-state projector is enough to show it.

## How it follows from the hypothesis
1. The hypothesis gives a normalised ψ (ψ†ψ = 1) for which Tr(evap(|ψ⟩⟨ψ|)²) has real part below 1.
2. Take P = |ψ⟩⟨ψ|. It is Hermitian (`pure_herm`).
3. Normalisation gives P·P = P, because ψ_i (Σ_k ψ̄_k ψ_k) ψ̄_j = ψ_i ψ̄_j (`pure_idem`, using `norm_sum`).
4. Normalisation also gives Tr P = 1 (`pure_trace`).
5. Suppose evap(P) were idempotent. Then purity(evap P) = Re Tr(evap P). By trace preservation this equals Re Tr P, which is 1 by step 4.
6. This contradicts step 1, so evap(P)·evap(P) ≠ evap(P).

## Why the hypothesis is needed
In the trivially unitary world, `evap` is the identity. It sends every idempotent to itself, so `Result` fails there. Linearity, trace preservation and positivity alone do not force any projector to lose sharpness. Only the loss of purity does.

```lean
/-- Some sharp rank-one yes/no question (a Hermitian idempotent of trace one)
is sent by evaporation to an operator that is no longer a projector. -/
def Result (w : World) : Prop :=
  ∃ P : Matrix (Fin w.n) (Fin w.n) ℂ,
    P.IsHermitian ∧ P * P = P ∧ P.trace = 1 ∧ w.evap P * w.evap P ≠ w.evap P
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline sentence matches `Result` exactly: there is a Hermitian, idempotent, trace-1 P whose image under evap is not idempotent. The extra prose goes further than the Lean statement in two places, but neither is formalised, so I don't count it against the match:
  - It calls P "a sharp yes/no question about the infalling matter" and concludes the dynamics "cannot act as an algebra map on observables." But `evap` is a map on states (Schrödinger picture), not on observables. The observable-side map would be its dual. Treating a state-side projector as an observable mixes the two pictures.
- **FROM_WILD.** The proof only uses the textbook fact that a trace-1 density matrix is pure exactly when ρ² = ρ, which is the same as Tr ρ² = 1.
  - P = |ψ⟩⟨ψ| is the pure state from the hypothesis, and trace preservation gives Tr evap(P) = 1.
  - So "evap(P) is not a projector" just restates "evap(P) has purity below 1" in different words. The Result is the hypothesis rewritten, not a consequence of it.
  - The argument doesn't touch black-hole physics, Hawking radiation, or the semiclassical-versus-holography question. Any CPTP-style map that takes some pure state to a mixed one (decoherence, a depolarising channel) gives the same Result.
  - The "why the hypothesis is needed" section is also trivial: it only notes that the identity map preserves projectors.
- **NOVELTY.** "Pure if and only if ρ² = ρ if and only if Tr ρ² = 1" is standard lecture-note material ([1803.07098](https://arxiv.org/pdf/1803.07098), [UMD CMSC657 Lecture 3](https://cs.umd.edu/class/fall2024/cmsc657/Lecture-3.pdf), [0804.2559](https://arxiv.org/pdf/0804.2559)).
  - That unitary conjugation preserves products, and that Hawking's superscattering operator $ doesn't factorise as S ⊗ S†, goes back to Hawking (1976) and is the standard framing in the literature, including the hypothesis's own source, [arXiv:1703.02140](https://arxiv.org/abs/1703.02140). I didn't run a separate search on the superscattering point.
- **Verdict:** not worth keeping. It's a correct restatement of a definition, not a new consequence of the wild hypothesis.
