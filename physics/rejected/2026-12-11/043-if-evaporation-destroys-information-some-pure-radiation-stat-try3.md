# If evaporation destroys information, some pure radiation state can never come out of a black hole

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [043-if-evaporation-destroys-information-some-pure-radiation-stat-try3.lean](043-if-evaporation-destroys-information-some-pure-radiation-stat-try3.lean)

## Result
Suppose evaporation turns at least one pure state into a mixed one. Then some pure state |φ⟩⟨φ| of the outgoing radiation can never be produced. No infalling density matrix, pure or mixed, evaporates into it. The only condition on φ is that it is nonzero. Since `evap` is linear and a positive multiple of a physical state is still positive, how φ is normalised does not matter.

This is a limit on what can come out. Losing information on the input side means some pure states are missing from the set of possible final radiation states. In the qubit model that destroys the most information, the only output is I/2.

## How it follows from the hypothesis
The proof is by contradiction. Assume every nonzero pure state |φ⟩⟨φ| equals `evap(ρ)` for some positive semidefinite ρ.

1. Then every rank-one positive matrix φφ* has a positive preimage. When φ = 0 the preimage is 0. Call the chosen preimage `pre φ`.
2. Polarisation gives uv* = ¼[(u+v)(u+v)* − (u−v)(u−v)* + i(u+iv)(u+iv)* − i(u−iv)(u−iv)*], so every uv* is in the range of `evap`. Every matrix can be written as Σ_j M e_j e_jᵀ, so `evap` is surjective. In finite dimension that means it is also injective.
3. Take the pure input P = ψψ* that the hypothesis sends to a mixed state, and let σ = evap(P). σ is positive with trace 1, so it can be written σ = Σ_j v_j v_j*. At least one v_k is nonzero, because otherwise σ = 0 and its trace could not be 1.
4. Let α = pre(v_k) and β = Σ_{j≠k} pre(v_j). Both are positive, and evap(α+β) = Σ_j v_j v_j* = σ = evap(P). Injectivity then gives α + β = P.
5. Rank-one lemma: if α and β are positive, α + β = ψψ*, and ψ*ψ = 1, then α = tψψ* for some t. First, α kills every x orthogonal to ψ. The reason is that x*αx + x*βx = 0 with both terms ≥ 0, so x*αx = 0. For a positive matrix that forces αx = 0 (a helper lemma proves this from the sum-of-squares form of α). So α = gψ*. Since α is Hermitian, also α = ψg*, which makes g a multiple of ψ.
6. So v_k v_k* = evap(α) = tσ. Here t ≠ 0 because v_k ≠ 0. That gives σ = t⁻¹ v_k v_k*, a multiple of a rank-one matrix.
7. Any such matrix has Tr(σ²) = (Tr σ)². Since Tr σ = 1, the purity of σ is 1. This contradicts the hypothesis that it is below 1.

## Why the hypothesis is needed
In the unitary world, where evap is the identity, every pure state is its own preimage, so the Result fails there. So linearity, trace preservation and positivity alone do not imply it. Steps 4 to 7 depend on the hypothesis that a pure input really turns into a mixed output. The converse does not hold. The qubit map ρ ↦ Tr(ρ)|0⟩⟨0| never outputs |1⟩⟨1|, but it sends every pure state to a pure state.

```lean
open Matrix
open scoped ComplexOrder

/-- Some pure outgoing state `|φ⟩⟨φ|` is never the result of evaporation,
whatever (positive) state of matter falls in. -/
def Result (w : World) : Prop :=
  ∃ φ : Fin w.n → ℂ, φ ≠ 0 ∧
    ∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → w.evap ρ ≠ pureState φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline and its first paragraph say the same thing as `Result`: there is a nonzero φ such that no positive semidefinite ρ is sent to φφ*. The remark that normalisation doesn't matter is correct. `Result` quantifies over all PSD ρ, including ones with trace ≠ 1, but by linearity that is the same as quantifying over density matrices. "The only output is I/2" is only a side remark about `evapWorld`, and "the converse does not hold" is not part of the claim, so neither one overstates it.
- **FROM_WILD.** The result is the contrapositive of a known fact about positive maps, and the physics adds nothing to it. Here is the chain:
  - Suppose a positive, trace-preserving linear map has every rank-one PSD matrix in its image of the PSD cone. Then it is surjective, so it is bijective.
  - Its inverse is then positive, so the map is an order automorphism of the PSD cone.
  - An order automorphism sends extreme rays to extreme rays. So pure states go to pure states.
  - The classification of bijective PSD-cone preservers is ρ ↦ AρA* or AρᵀA* (usually credited to Schneider/Choi). Add trace preservation and you get Wigner's theorem: unitary or antiunitary.
  - The well-known channel version says a channel with a positive (or CP) inverse is unitary.

  The step-by-step proof in the English (polarisation → surjectivity → injectivity → rank-one decomposition) is a hand-rolled version of that standard argument. The "wild" hypothesis enters only as the abstract condition "evap is not purity-preserving on some pure input." That is just the generic linear-algebra property of being a non-automorphic positive map. Black holes, Hawking's argument and the semiclassical/holographic debate do nothing in it. Any noisy channel (depolarising, amplitude damping) has the same property for the same reason. So the result follows from known mathematics plus the modelling assumptions, and the hypothesis is a relabelling. In physics language: "a non-unitary channel can't reach every pure output state" is textbook. One small thing to note: the model doesn't require complete positivity. That makes the statement slightly more general but no less standard, because the positive-inverse ⇒ Wigner-type argument only needs positivity.
- **Searches:** I ran (1) linear preservers of the PSD cone, form X ↦ AXA*/AXᵀA*; (2) "quantum channel with positive inverse must be unitary." Both turned up the standard results. I did not check the primary attributions (Choi/Schneider, Wigner, Chefles–Jozsa–Winter); they come from secondary sources.
  - [arXiv:1804.00918](https://arxiv.org/pdf/1804.00918): a bijective trace-preserving channel with positive inverse is unitary or antiunitary
  - [nLab: unitary quantum channel](https://ncatlab.org/nlab/show/unitary+quantum+channel): every invertible channel with a channel inverse is unitary
  - [quant-ph/0505095](https://arxiv.org/pdf/quant-ph/0505095): an invertible channel has a CP inverse iff it is unitary
  - [arXiv:2401.04672](https://arxiv.org/html/2401.04672v2): the inverse of a non-unitary channel is not positive
  - [PJM 1967](https://msp.org/pjm/1967/23-1/p14.xhtml) and the [preserver survey arXiv:2602.21030](https://arxiv.org/pdf/2602.21030): background on PSD-cone preserver problems
- **Verdict:** Not worth keeping as a result that comes from the wild hypothesis. It's a correct Lean formalisation of a standard fact: a non-reversible channel's image misses some pure states.
