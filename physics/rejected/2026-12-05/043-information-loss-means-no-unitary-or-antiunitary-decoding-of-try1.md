# Information loss means no unitary or antiunitary decoding of the Hawking radiation recovers every pure state

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [043-information-loss-means-no-unitary-or-antiunitary-decoding-of-try1.lean](043-information-loss-means-no-unitary-or-antiunitary-decoding-of-try1.lean)

## Result
Take any world where evaporation is linear, preserves trace and preserves positivity, and where some normalised pure state comes out mixed. In that world, no symmetry transformation of quantum mechanics recovers the infalling state from the radiation. By Wigner's theorem, these symmetries are the unitaries `ρ ↦ U ρ U†` and the antiunitaries `ρ ↦ U ρᵀ U†`. For every unitary `U` there is a normalised pure infalling state `ψ` on which both decodings fail:

- `U · evap(|ψ⟩⟨ψ|) · U† ≠ |ψ⟩⟨ψ|`
- `U · evap(|ψ⟩⟨ψ|)ᵀ · U† ≠ |ψ⟩⟨ψ|`

So an observer who collects all the radiation and applies any unitary or antiunitary decoding cannot reconstruct the infalling matter.

## How it follows from the hypothesis
1. For a normalised `ψ`, `Tr((|ψ⟩⟨ψ|)²) = (ψ†ψ)² = 1`. The trace expands as a double sum, which factors into the product of two single sums (`purity_pure`).
2. Unitary conjugation does not change purity. Since `U†U = 1`, `(UσU†)(UσU†) = U σ² U†`, and by cyclicity of the trace `Tr(U σ² U†) = Tr(σ²)` (`purity_conj`).
3. Transposition does not change purity, because `σᵀσᵀ = (σσ)ᵀ` and `Tr(Xᵀ) = Tr X` (`purity_transpose`).
4. The hypothesis gives a normalised `ψ` with `purity(evap |ψ⟩⟨ψ|) < 1`. Suppose a decoding returned `|ψ⟩⟨ψ|`, and apply `purity` to both sides. By steps 2 and 3 the left side equals `purity(evap |ψ⟩⟨ψ|)`, which is less than 1. By step 1 the right side is `1`. This is a contradiction. The same `ψ` works for every `U` and for both decodings (`main`).

## Why the hypothesis is needed
In `unitaryWorld`, evaporation is the identity. The decoding `U = 1` then recovers every state exactly, so `Result` fails there (`needs`). The converse is false, so it is not proved. A channel that sends every state to one fixed pure state destroys information but keeps purity at 1. The hypothesis fails for that channel, yet the result still holds. So the result depends on the specific feature named in the hypothesis, pure states becoming mixed, and not just on losing distinguishability.

```lean
open Matrix

/-- No unitary or antiunitary (Wigner symmetry) decoding of the final radiation
returns every normalised pure infalling state. -/
def Result (w : World) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin w.n) ℂ, ∃ ψ : Fin w.n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
    U * w.evap (pureState ψ) * star U ≠ pureState ψ ∧
    U * (w.evap (pureState ψ))ᵀ * star U ≠ pureState ψ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core English claim fits `Result`. For every unitary U there is one normalised ψ on which both U·evap(|ψ⟩⟨ψ|)·U† and U·evap(|ψ⟩⟨ψ|)ᵀ·U† fail to equal |ψ⟩⟨ψ|. Writing the antiunitary action as ρ ↦ UρᵀU† is fine, because evap outputs are PSD and therefore Hermitian, so ρ̄ = ρᵀ. Three caveats, none fatal. (a) The text says the observer "cannot reconstruct the infalling matter", but `Result` only rules out Wigner-symmetry decodings, not general channels or measurements. The title states the restriction correctly, but the conclusion paragraph overreaches a little. (b) The section on why the hypothesis is needed makes an unproved side claim: that a channel sending everything to a fixed pure state satisfies `Result` but not `Hypothesis`. Lean only proves `needs`, and that claim is commentary, not part of `Result`. (c) The order of quantifiers (∀U ∃ψ) is weaker than the proof gives, which is ∃ψ ∀U. That is harmless but undersold.
- **FROM_WILD: NO.** The hypothesis is "some pure state goes to a state with Tr ρ² < 1". `Result` follows from it plus textbook facts: Tr ρ² is invariant under unitary conjugation and under transposition, and every pure state has Tr ρ² = 1. That is one line of linear algebra, and it is just the definition of "non-unitary" written another way. The hypothesis says purity drops; the result says no purity-preserving map undoes the drop. This is a restatement. None of the physics that makes the hypothesis wild matters here: no horizons, no semiclassical argument, no holography. Linearity, trace preservation and positivity preservation are never used, so the World structure is decorative. Physically, the argument is an algebraic check that "pure→mixed ⇒ not unitary", which is the hypothesis's own "so quantum evolution is not unitary" clause.
- **NOVELTY: KNOWN.** This goes back to Hawking's 1976–82 point that the superscattering operator $ cannot factorise as S S† once pure states evolve to mixed ones. The standard purity criterion (Tr ρ² = 1 for pure, < 1 for mixed) appears in the information-loss literature, for example Srednicki's "Is Purity Eternal?". The search turned up these, along with surveys that cover Hawking's superscattering proposal.
- **Verdict: not worth keeping.** It is a correct but trivial unpacking of the definition and adds nothing physical.

Sources:
- [Is Purity Eternal? (hep-th/9206056)](https://arxiv.org/pdf/hep-th/9206056)
- [Quantum Aspects of Gravity (astro-ph/9412046)](https://arxiv.org/pdf/astro-ph/9412046)
- [CPT and Superstring (hep-ph/9607434)](https://arxiv.org/pdf/hep-ph/9607434)
- [Black Hole Information (hep-th/9305040)](https://arxiv.org/pdf/hep-th/9305040)
- [Black Hole Evaporation. A Survey (hep-th/9412189)](https://arxiv.org/pdf/hep-th/9412189)
- [Unruh & Wald 2017 (1703.02140)](https://arxiv.org/abs/1703.02140)
