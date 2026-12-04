# Information loss rules out every evaporation law that sends pure states to pure states: unitary, antiunitary, or reset to a fixed pure state

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [043-information-loss-rules-out-every-evaporation-law-that-sends-try2.lean](043-information-loss-rules-out-every-evaporation-law-that-sends-try2.lean)

## Result
Suppose evaporation sends some normalised pure state to a mixed state. Then none of the following three kinds of evaporation law can describe the world:

1. **Single-operator law:** ρ ↦ A ρ A† for any matrix A. A does not have to be unitary or invertible. This covers unitary dynamics and every single-branch filtering or isometric process.
2. **Transposed single-operator law:** ρ ↦ A ρᵀ A† for any matrix A. When A is unitary, this is how an antiunitary (time-reversal type) Wigner symmetry acts on density matrices.
3. **Total-erasure law:** ρ ↦ Tr(ρ) |φ⟩⟨φ| for any vector φ. Here the hole forgets everything and always emits the same pure state.

The third item is the surprising one. A black hole cannot destroy information in Hawking's sense by resetting to one fixed pure final state. That kind of erasure removes every difference between infalling states, but it still conflicts with the hypothesis. So information loss of the hypothesised kind needs real branching into a mixture. No unitary or antiunitary law, no single-operator law, and no erasure to a fixed pure state can produce it.

## How it follows from the hypothesis
1. Take a normalised ψ with purity(evap|ψ⟩⟨ψ|) < 1. Then Tr|ψ⟩⟨ψ| = ψ†ψ = 1 (`trace_pureState`).
2. For any vector φ, Tr((|φ⟩⟨φ|)²) = (Tr|φ⟩⟨φ|)². So a rank-one matrix |φ⟩⟨φ| with trace 1 has purity exactly 1 (`trace_pureState_mul`, `purity_of_trace_one`).
3. Conjugating a pure state by any matrix gives another rank-one matrix: A|ψ⟩⟨ψ|A† = |Aψ⟩⟨Aψ| (`mul_vecMulVec'`, `vecMulVec_mul'`, `star_mulVec'`, `conj_pureState`). Transposing does too: (|ψ⟩⟨ψ|)ᵀ = |ψ̄⟩⟨ψ̄| (`transpose_pureState`).
4. Under each of the three laws, evap|ψ⟩⟨ψ| equals |χ⟩⟨χ| for some vector χ. The vector is Aψ, Aψ̄ or φ respectively. For the erasure law this step uses Tr|ψ⟩⟨ψ| = 1.
5. Trace preservation gives Tr|χ⟩⟨χ| = Tr|ψ⟩⟨ψ| = 1. By step 2 the final state then has purity 1. This contradicts the hypothesis, so each law is ruled out.

## Why the hypothesis is needed
In `unitaryWorld`, evolution is the identity, which is the single-operator law with A = 1. So `Result` fails there (`needs`). Without the claim that some pure state becomes mixed, each of the three laws is consistent with linearity, trace preservation and positivity. They are excluded only because a pure state turns into a mixed one.

```lean
open Matrix

/-- Evaporation is implemented by a single operator `A` (unitary or not). -/
def conjLaw (w : World) (A : Matrix (Fin w.n) (Fin w.n) ℂ) : Prop :=
  ∀ ρ, w.evap ρ = A * ρ * Aᴴ

/-- Evaporation is implemented by a single operator after transposition
(the action of an antiunitary symmetry when `A` is unitary). -/
def antiLaw (w : World) (A : Matrix (Fin w.n) (Fin w.n) ℂ) : Prop :=
  ∀ ρ, w.evap ρ = A * ρᵀ * Aᴴ

/-- Evaporation completely erases the input and emits a fixed pure state `φ`. -/
def resetLaw (w : World) (φ : Fin w.n → ℂ) : Prop :=
  ∀ ρ, w.evap ρ = ρ.trace • pureState φ

/-- No single-operator law, no transposed single-operator law, and no
total erasure to a fixed pure state describes the evaporation. -/
def Result (w : World) : Prop :=
  ∀ (A : Matrix (Fin w.n) (Fin w.n) ℂ) (φ : Fin w.n → ℂ),
    ¬ conjLaw w A ∧ ¬ antiLaw w A ∧ ¬ resetLaw w φ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline claims more than `Result` proves. It says information loss "rules out every evaporation law that sends pure states to pure states." `Result` excludes only three named families: ρ ↦ AρA†, ρ ↦ AρᵀA†, and ρ ↦ Tr(ρ)|φ⟩⟨φ|. "Every" would need a classification theorem saying linear, trace-preserving maps that keep pure states pure are exactly these three forms. That theorem is neither stated nor proved. The body text also adds things `Result` does not contain: "the third item is the surprising one" and "information loss … needs real branching into a mixture." The second is an interpretation, not part of the formal result.
- **FROM_WILD.** Each of the three laws sends a rank-one, trace-1 matrix to another rank-one, trace-1 matrix, and that has purity 1. So each law sends every pure state to a pure state. The hypothesis says some pure state becomes mixed. `Result` is therefore just the contrapositive of an elementary linear-algebra fact (A|ψ⟩⟨ψ|A† = |Aψ⟩⟨Aψ|, and Tr(P²) = (Tr P)² for rank-one P). The hypothesis is only used to supply the counterexample state, which makes `Result` a restatement of the hypothesis. Nothing about black holes, evaporation, or the Unruh–Wald argument plays any role. Any non-purity-preserving channel, such as a noisy fibre, satisfies the same theorem. The "surprising" erasure case is not surprising: a fixed pure output is pure by definition. The `needs` witness (n = 1, identity map) only shows the hypothesis isn't empty. It doesn't show the hypothesis does any real work.
- **NOVELTY.** That rank-one Kraus maps (and transposed or constant ones) preserve purity is textbook quantum information. A channel that turns a pure state into a mixed one has Kraus rank above 1 and so isn't a single-operator law. Which linear maps send pure states to pure states has been studied in the linear-preserver literature: Wigner's theorem for unitary and antiunitary maps, and finite-dimensional lemmas on maps ψ with ψ(Pₘ) ⊆ Pₙ (arXiv 1012.4221 and 1210.2155). The search snippets cut off before listing the cases, so I couldn't confirm their exact list. The elementary fact `Result` relies on is standard either way.
- **Verdict:** discard. It is a trivial contrapositive dressed in black-hole language, and the headline overclaims.

Searches: "linear maps preserving pure states density matrices characterization A ρ A* or transpose or constant".

Sources:
- [arXiv 1012.4221 (pure-state preserver lemma)](https://ar5iv.arxiv.org/html/1012.4221)
- [arXiv 1210.2155 – Linear maps preserving separability of pure states](https://arxiv.org/pdf/1210.2155)
- [arXiv 1909.05086 – On the Preservers of Maximally Entangled States](https://arxiv.org/pdf/1909.05086)
- [arXiv quant-ph/0005004 – Characterization of CPTP maps on 2x2 matrices](https://arxiv.org/pdf/quant-ph/0005004)
- [Hypothesis source: arXiv 1703.02140](https://arxiv.org/abs/1703.02140)
