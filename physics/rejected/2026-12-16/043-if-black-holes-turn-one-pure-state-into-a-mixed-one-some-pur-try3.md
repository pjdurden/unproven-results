# If black holes turn one pure state into a mixed one, some pure state of radiation can never come out, whatever falls in

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [043-if-black-holes-turn-one-pure-state-into-a-mixed-one-some-pur-try3.lean](043-if-black-holes-turn-one-pure-state-into-a-mixed-one-some-pur-try3.lean)

## Result

In any world of the model where the hypothesis holds, there is a normalised pure state `φ` of the final radiation that evaporation never produces. No infalling state, pure or mixed, evaporates to `|φ⟩⟨φ|`.

So losing information about the past also restricts the future. Some perfectly legitimate pure state of the radiation, in the same Hilbert space, is unreachable from every initial condition. The hypothesis concerns what one input turns into. The result concerns an output that no input reaches.

Scope: the model is finite-dimensional, with the same asymptotic Hilbert space before and after, as in the given `World`. The proof shows that a forbidden `φ` exists, but does not identify it.

## How it follows from the hypothesis

Let `E` be the evaporation map and `ψ` a normalised state with `E(|ψ⟩⟨ψ|) = σ` mixed. Suppose, for contradiction, that every normalised pure state is the output of some positive matrix.

1. Every positive matrix is a finite sum of terms `|v⟩⟨v|` (`psd_factor`, `psd_ind`). By rescaling and adding preimages, every positive matrix is then the output of a positive matrix (`lift_all`).
2. Every matrix `A` is a complex combination of four positive matrices `(A + z)†(A + z)` with `z = 1, i, -1, -i`. So `E` is surjective (`evap_surj`). A surjective linear map of a finite-dimensional space to itself is injective.
3. Since `σ` is positive with trace 1, it contains a nonzero piece: `σ = |v⟩⟨v| + τ` with `τ` positive (`peel`).
4. By step 1, `|v⟩⟨v| = E(ρ₁)` and `τ = E(ρ₂)` with `ρ₁, ρ₂` positive. By injectivity, `ρ₁ + ρ₂ = |ψ⟩⟨ψ|`.
5. A pure state cannot be split into different positive pieces. The weight of each `ρᵢ` outside `ψ` is nonnegative and the two weights sum to zero, so `ρ₁ = c |ψ⟩⟨ψ|` with `c = Tr ρ₁` (`pure_gap`).
6. Applying `E` gives `|v⟩⟨v| = c σ` with `c ≠ 0`. So `σ` is proportional to a rank-one projector and has trace 1, which forces `Tr(σ²) = 1`. This contradicts the hypothesis that `σ` is mixed.

## Why the hypothesis is needed

Linearity, trace preservation and positivity alone do not forbid any final state. Under unitary evolution every pure state `φ` is reached, from `U†φ`. The theorem `needs` proves this failure for the trivial unitary world, where each pure state is its own preimage. The assumption that some pure state becomes mixed is used in step 6, and without it there is no contradiction.

The result is not a reformulation of the hypothesis, because the converse fails. A map that resets every input to one fixed pure state also has unreachable pure outputs in dimension at least 2, yet it never produces a mixed state from a pure one. This last remark is a hand argument and is not part of the Lean code.

```lean
open Matrix
open scoped ComplexOrder

/-- Some normalised pure state `φ` of the final radiation is never produced:
no physical state `ρ` of the infalling matter, pure or mixed, evaporates to `|φ⟩⟨φ|`. -/
def Result (w : World) : Prop :=
  ∃ φ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 ∧
    ∀ ρ : Matrix (Fin w.n) (Fin w.n) ℂ, ρ.PosSemidef → w.evap ρ ≠ pureState φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN

NOTES:

**Verdict:** not worth keeping as a discovery. The deduction is sound and does use the hypothesis, but Don Page published the same statement in 1993, in the same black-hole setting.

**1. Match**
- `Result` says there is a normalised φ such that no positive semidefinite ρ has `evap ρ = |φ⟩⟨φ|`. The English says the same: some pure state of the radiation is never the output, for any pure or mixed input.
- "Can never come out" must be read as "is never the final state". φ can still have nonzero probability when the radiation is measured. The body of the claim makes this reading clear; the headline does not.
- The headline also omits that the model is finite-dimensional with equal input and output spaces. The Scope paragraph states this, so I do not count it as overclaiming.
- That restriction is essential. If the input space is larger than the output space, or the space is infinite-dimensional, the result can fail. For example, with H ≅ H⊗K, tracing out K sends some pure states to mixed ones, yet every pure state is still reached. The result therefore should not be presented as a statement about real black holes.

**2. From the wild part**
- The modelling assumptions alone do not give the result, because unitary worlds reach every pure state.
- The pure-to-mixed assumption is used for an arbitrary `evap`, not just for one chosen example. It supplies the contradiction in the last step.
- The result is not a restatement. The converse fails, since a map that resets everything to one fixed pure state has unreachable pure states but never turns a pure state into a mixed one.
- The main weakness is that this is close to the contrapositive of a Wigner/Kadison-type fact: a positive trace-preserving map on M_n that reaches every pure state is a unitary or antiunitary conjugation. The mathematics is short and standard in style, and the black-hole content is only interpretation.

**3. Novelty**
- **Direct hit:** D. N. Page, "Black Hole Information" (1993), Section 1. Page discusses a nonunitary superscattering operator between spaces of the same finite dimension. Page writes that "there are hypothetical positive-semidefinite final density matrices (e.g., pure states) that have no pre-images by" the operator "in the space of positive-semidefinite initial density matrices." Page adds that the inverse "would map them to matrices with one or more negative eigenvalues." I read this through an extraction of the ar5iv HTML, where the operator symbol was garbled, not in the PDF itself.
    - https://arxiv.org/pdf/hep-th/9305040
    - https://ar5iv.labs.arxiv.org/html/hep-th/9305040
- **What Page does differently:** a search summary says Page's condition is an operator that increases entropy and decreases Tr ρ². Page also treats the generic, invertible case as a remark. The Lean version needs only one pure state to become mixed, and it covers non-invertible maps. That is a modest sharpening and a formal proof, not a new idea.
- **Page undercuts the gloss:** Page uses this observation while arguing that nonunitary evolution need not mean absolute loss of information, because a generic operator is invertible on its range. The claim's line "losing information about the past also restricts the future" misses this.
- **Related work, from search summaries only:**
    - Strominger, "White Holes, Black Holes and CPT in Two Dimensions": the black-hole S-matrix takes pure states to mixed but not mixed to pure, and has no inverse. https://ar5iv.labs.arxiv.org/html/hep-th/9307079
    - "Symmetry witnesses": positive maps that are surjective on pure states and unitary or antiunitary conjugation. https://arxiv.org/pdf/1703.05546
    - "Wigner's Theorem and geometry of extreme positive maps". https://arxiv.org/pdf/0904.4589
    - "A universal set of qubit quantum channels": a non-unitary qubit channel has at most two pure outputs, which is stronger than this result for n = 2 when the map is completely positive. https://arxiv.org/pdf/1306.0495
- **Searches run:**
    - positive trace-preserving maps whose image contains all pure states
    - pure outputs of quantum channels
    - superscattering operators with unreachable final pure states
    - Wigner/Kadison surjectivity on states
    - Page's "pre-images" passage
