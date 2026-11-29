# Information loss makes some perfectly distinguishable infalling states produce overlapping radiation

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [043-information-loss-makes-some-perfectly-distinguishable-infall-try2.lean](043-information-loss-makes-some-perfectly-distinguishable-infall-try2.lean)

## Result
Suppose evaporation sends some normalised pure state to a mixed state. Then there are two infalling states that can be told apart with certainty but whose radiation cannot. Concretely, there are density operators ρ and τ (positive semidefinite, of any normalisation) with ρτ = 0, so they have orthogonal supports and one measurement separates them perfectly. Their final radiation states still overlap: Tr(evap(ρ) · evap(τ)) ≠ 0. In words, information loss always shows up as a pair of perfectly distinguishable configurations that the black hole partly merges. It is not limited to the purity of a single state.

## How it follows from the hypothesis
Argue by contradiction. Suppose evaporation keeps every pair of positive semidefinite (PSD) operators with ρτ = 0 apart: Tr(evap ρ · evap τ) = 0. Write M = evap(1).

1. **Projector facts.** For a unit vector v, the operator P = |v⟩⟨v| is Hermitian and idempotent. So both P and 1 − P are PSD, because each equals XᴴX for X = P or X = 1 − P. Also P(1 − P) = 0.
2. **A key identity.** Apply the assumption to ρ = P_v and τ = 1 − P_v, then use linearity of evap. For every unit v this gives Tr(evap(P_v) · M) = Tr(evap(P_v)²).
3. **A purity bound.** For any PSD σ with trace 1, Re Tr(σ²) ≤ 1. The proof uses the 2×2 principal minors: each has determinant ≥ 0, so Re(σ_ij σ_ji) ≤ Re(σ_ii σ_jj). Summing over i and j gives Re Tr(σ²) ≤ (Tr σ)² = 1.
4. **Summing over the standard basis.** The projectors onto e_k add up to 1, so M = Σ_k evap(P_{e_k}). Step 2 then gives Tr(M²) = Σ_k Tr(evap(P_{e_k})²). By step 3 this is at most n. Trace preservation gives Tr M = n.
5. **M is the identity.** M − 1 is Hermitian, so Tr((M − 1)ᴴ(M − 1)) = Tr(M²) − 2n + n. By step 4 its real part is ≤ 0. It is also the trace of a PSD matrix, so it is ≥ 0. Hence it equals 0, which forces M = 1.
6. **Contradiction.** Take the state ψ from the hypothesis. By steps 2 and 5, purity(evap(P_ψ)) = Re Tr(evap(P_ψ) · 1) = Re Tr(P_ψ) = 1. The hypothesis says this purity is below 1.

## Why the hypothesis is needed
In the unitary world (n = 1, evap = id), every pair with ρτ = 0 gives Tr(evap ρ · evap τ) = Tr(ρτ) = 0, so `Result` fails there. The same holds for any unitary evolution. Overlapping radiation from distinguishable infalling states only appears once the evolution can turn a pure state into a mixed one.

```lean
open Matrix
open scoped ComplexOrder

/-- Two perfectly distinguishable infalling configurations (positive operators with
orthogonal supports, `ρ * τ = 0`) whose final radiation states overlap. -/
def Result (w : World) : Prop :=
  ∃ ρ τ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef ∧ τ.PosSemidef ∧ ρ * τ = 0 ∧
    (w.evap ρ * w.evap τ).trace ≠ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement is faithful. `Result` asks for positive semidefinite ρ and τ with ρτ = 0 whose images satisfy Tr(evap ρ · evap τ) ≠ 0, and the text says exactly that. One wording point: the trace inequality is about complex numbers, and "overlap" glosses it loosely. That is harmless, because for positive semidefinite images the trace is real and non-negative. The text does not claim more than `Result`. The sentence "information loss always shows up as…" is only the implication restated.
- **Not from the wild part.** The physics in the hypothesis does no work. Only two things are used: evap is linear, trace-preserving and positive (the modelling assumptions), and evap fails to keep some pure state pure. The proof is a fact about any such map: if it sends orthogonal states to orthogonal images, it must be unital and keep pure states pure. That is a Wigner-type theorem, and the proof in steps 1–6 is the standard argument. Replace "black hole evaporation" with any noisy qubit channel, such as the depolarising witness, and nothing changes. The result is also nearly a restatement. "Information loss" in the Hawking–Unruh–Wald debate already means that distinguishable inputs lose distinguishability, and the data-processing inequality and channel-reversibility results say this about every non-invertible channel. The implication does not run backwards: the map ρ ↦ Tr(ρ)|φ⟩⟨φ| satisfies `Result` but not `Hypothesis`. So `Result` is a strictly weaker, generic consequence and says nothing new about black holes.
- **Novelty.** I ran one search: "trace-preserving positive map preserving orthogonality of states maps pure states to pure states unital theorem".
  - arXiv:1303.6624 studies trace-preserving positive maps that keep orthogonal states orthogonal. It shows the property only needs checking on pairs of pure states and connects such maps to Wigner's theorem.
  - arXiv:1307.5370 shows that positive trace-preserving maps of norm one are unital, which is the same as step 5 here.
  - arXiv:0710.4554 gives the route from "pure states go to pure states" to "unitary" via Wigner, under a bijectivity assumption on the pure states.
  - The contrapositive of these results is `Result`.
- **Verdict.** Don't keep it. It is a correct formalisation of a textbook fact about quantum channels, and the black-hole hypothesis appears only as a label.

Sources:
- [Stochastic Isometries in Quantum Mechanics (arXiv:1303.6624)](https://arxiv.org/pdf/1303.6624)
- [Jarzynski equality for quantum stochastic maps (arXiv:1307.5370)](https://arxiv.org/pdf/1307.5370)
- [Maps and inverse maps in open quantum dynamics (arXiv:0710.4554)](https://arxiv.org/pdf/0710.4554)
- [Hypothesis source (arXiv:1703.02140)](https://arxiv.org/abs/1703.02140)
