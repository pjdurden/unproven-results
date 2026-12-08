# Information loss makes evaporation impossible to invert by any positive map, in either direction

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [043-information-loss-makes-evaporation-impossible-to-invert-by-a-try2.lean](043-information-loss-makes-evaporation-impossible-to-invert-by-a-try2.lean)

## Result
Suppose some normalised pure state of infalling matter comes out as mixed radiation. Then no linear map R that sends positive semidefinite matrices to positive semidefinite matrices can undo evaporation, from either side:

1. No such R satisfies R ∘ evap = id. So nothing can decode the infalling state from the radiation.
2. No such R satisfies evap ∘ R = id. So no linear rule can choose the infalling matter, as a function of a target radiation state, so that the hole emits that state.

The decoder R does not need to conserve probability or be completely positive. It only needs to be linear and send positive matrices to positive matrices.

## How it follows from the hypothesis
1. **A one-sided inverse is two-sided.** Suppose R ∘ evap = id. Then evap is injective. On a finite-dimensional space an injective endomorphism is also surjective, so evap ∘ R = id as well (`inv_comm`). Both forbidden cases therefore reduce to the single lemma `no_inverse`.
2. **Set up the pure state and its image.** Let P = |ψ⟩⟨ψ| be the pure state and σ = evap P its mixed image. Then σ is positive semidefinite with trace 1, and R σ = P.
3. **Pick a basis vector.** Some diagonal entry c = σ_kk is nonzero, and since σ is positive semidefinite, c > 0. Let X = |e_k⟩⟨e_k|. The sandwich lemma `pure_sandwich` gives XσX = cX.
4. **A matrix below cσ.** Let B = σXσ, which is positive semidefinite. With M = c·1 − Xσ, one computes M†σM = c(cσ − B). This identity is a Cauchy–Schwarz bound written as a matrix equation, and it shows that B lies below cσ in the positive order.
5. **Apply R.** R(B) is positive semidefinite, and so is c²P − c·R(B).
6. **Pure states are extremal (`below_pure`).** If A ≥ 0 and sP − tA ≥ 0 with t > 0, then A kills every vector that P kills. Hence A = PAP, which is a multiple of P. So R(B) = bP.
7. **Pull back.** Applying evap gives B = b·σ. Sandwiching between copies of X gives b = c ≠ 0. Taking traces gives b = ⟨e_k|σ²|e_k⟩.
8. **σ is pure after all.** Expanding B² in two ways gives b²·σ² = b²·σ, so σ² = σ. Then purity(σ) = Tr σ = 1, which contradicts the hypothesis that σ is mixed.

## Why the hypothesis is needed
In the one-dimensional world with unitary evolution (evap = id), R = id is a positivity-preserving linear map that inverts evaporation, so `Result` fails there. In the proof, the hypothesis supplies the mixed state σ, and the existence of an inverse forces that state to be pure.

```lean
open Matrix
open scoped ComplexOrder

/-- Evaporation cannot be inverted, on either side, by any linear map that preserves
positivity: the radiation cannot be decoded, and the hole cannot be steered. -/
def Result (w : World) : Prop :=
  (¬ ∃ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
      (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) ∧
      R ∘ₗ w.evap = LinearMap.id) ∧
  (¬ ∃ R : Matrix (Fin w.n) (Fin w.n) ℂ →ₗ[ℂ] Matrix (Fin w.n) (Fin w.n) ℂ,
      (∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → (R ρ).PosSemidef) ∧
      w.evap ∘ₗ R = LinearMap.id)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The formal `Result` is narrower than its English gloss.
  - `Result` only rules out a *linear, positivity-preserving* map R that is an exact left inverse or right inverse of `evap` on *all* matrices. The English summary says "So nothing can decode the infalling state from the radiation." That is a much stronger claim. The theorem does not exclude nonlinear decoders, approximate decoders, decoders that use extra systems (as in the Page curve and Hayden–Preskill discussions), or decoders that only need to work on physical states.
  - The "the hole cannot be steered" reading of evap∘R = id adds physical meaning that the formal statement does not carry.
  - The core statement ("no positive R with R∘evap = id or evap∘R = id") does match. But the conclusions drawn from it overclaim, so by the "if unsure, NO" rule this gets NO.
- **FROM_WILD:** The proof uses only the formal content of the hypothesis: some trace-preserving positive map sends a pure state to a mixed one. Nothing in it depends on black holes, so `evap` could be any non-purity-preserving channel. The result is the contrapositive of a standard fact:
  - If a positive map has a positive inverse, it is an order automorphism of the PSD cone. Such maps preserve extreme rays, i.e. rank-one matrices (Kadison; Schneider's characterisation of maps of the form X ↦ AXA† or AXᵀA†).
  - With trace preservation added, this means pure states go to pure states.
  
  So the result is: "a channel that maps some pure state to a mixed state has no positive inverse." That follows from known mathematics plus the modelling assumptions. The black-hole content adds nothing. The fact that a one-sided inverse is two-sided is ordinary finite-dimensional linear algebra.
- **NOVELTY:** This is textbook material. Nielsen & Chuang Exercise 3.2/8.x: a CPTP map on a fixed space is invertible by a CPTP map iff it is unitary. Nayak & Sen generalise this to maps where the output dimension changes, and explicitly note that the depolarizing channel is invertible as a linear map but its inverse is not even positive. That is exactly the evapWorld witness used here. The only weakening in this formalisation is requiring R to be positive rather than CP or trace-preserving. Kadison/Schneider on order isomorphisms of the PSD cone already covers that. On the physics side, "information loss ⇒ the $-matrix is not invertible" is Hawking's 1976 point and is standard. Searched: "quantum channel inverse positive map must be unitary invertible quantum operations Nayak Sen."
- **Verdict:** Not worth keeping. It is a correct but known order-isomorphism fact relabelled as black-hole physics, and the English summary overstates it.

Sources:
- [Nayak & Sen, Invertible Quantum Operations and Perfect Encryption of Quantum States (quant-ph/0605041)](https://www.arxiv.org/abs/quant-ph/0605041)
- [ar5iv version](https://ar5iv.labs.arxiv.org/html/quant-ph/0605041)
- [nLab: unitary quantum channel](https://ncatlab.org/nlab/show/unitary+quantum+channels)
