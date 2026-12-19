# Information loss is generic: arbitrarily close to any infalling state there is one that evaporates into a mixed state

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [043-information-loss-is-generic-arbitrarily-close-to-any-infalli-try2.lean](043-information-loss-is-generic-arbitrarily-close-to-any-infalli-try2.lean)

## Result
Take a world where evaporation turns at least one normalised pure state into a mixed state. Pick any state vector φ for the infalling matter and any tolerance ε > 0. Then some vector φ' has every component within ε of φ, and the radiation `evap(|φ'⟩⟨φ'|)` that φ' produces is mixed, meaning Tr(ρ²) ≠ (Tr ρ)². This test does not depend on normalisation: for a normalised state it says the purity is not 1.

Put the other way round: suppose evaporation keeps every state in some small open region of infalling states pure. Then it cannot destroy information for any state at all. Information loss cannot be confined to a few special states. It shows up next to every state.

## How it follows from the hypothesis
1. Fix the lossy normalised vector ψ from the hypothesis and an arbitrary φ. Along the real line t ↦ φ + tψ we have `pureState(φ + tψ) = P_φ + t·(φψ† + ψφ†) + t²·P_ψ` (`pureState_line`).
2. `evap` is linear, so the radiation state is `X(t) = A + tB + t²C`, where A = evap(P_φ), B = evap(φψ† + ψφ†) and C = evap(P_ψ) (`hX`).
3. Expand the traces: g(t) = Tr X(t)² − (Tr X(t))² is a real polynomial of degree at most 4 in t, with t⁴ coefficient Tr C² − (Tr C)² (`purity_quad`, `trace_re_quad`, `quad_expand'`).
4. Trace preservation gives Tr C = Tr P_ψ = ψ†ψ = 1. The hypothesis gives Tr C² < 1. So the t⁴ coefficient is nonzero (`hC`, `h4`).
5. A nonzero real polynomial has only finitely many roots, but every interval (0, δ) is infinite. So g(t) ≠ 0 for some t in (0, δ) (`exists_small_nonroot`).
6. Take δ = ε/(‖ψ‖+1). Then φ' = φ + tψ satisfies |φ'_i − φ_i| = t|ψ_i| < ε, and g(t) ≠ 0 says exactly that evap(|φ'⟩⟨φ'|) is mixed.

## Why the hypothesis is needed
In `unitaryWorld` (dimension 1, evolution is the identity), every output `|φ'|²` is a 1×1 matrix with real entry r, so Tr ρ² = r² = (Tr ρ)². No vector anywhere evaporates to a mixed state, and `Result` fails (theorem `needs`).

What actually drives the proof is the hypothesis: one lossy direction ψ makes the leading coefficient of the quartic nonzero. Without that, the polynomial could vanish identically along every line, which is what happens in a unitary world.

```lean
open Matrix

/-- Information loss is generic: given any infalling state vector `φ` and any
tolerance `ε > 0`, some state vector `φ'` with every component within `ε` of `φ`
evaporates into a mixed state, `Tr(ρ²) ≠ (Tr ρ)²`. -/
def Result (w : World) : Prop :=
  ∀ φ : Fin w.n → ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ φ' : Fin w.n → ℂ, (∀ i, ‖φ' i - φ i‖ < ε) ∧
      purity (w.evap (pureState φ')) ≠ ((w.evap (pureState φ')).trace.re) ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
1. **MATCH.** The English matches `Result`. For a positive semidefinite ρ, Tr(ρ²) ≤ (Tr ρ)², with equality exactly when rank ρ ≤ 1. So "mixed" is the right reading of `purity ≠ (trace.re)²`, and normalisation doesn't matter. Trace preservation makes `trace.re` equal to ‖φ'‖², so nothing is lost by taking the real part. The vector φ' is not normalised, but the English says so. Scaling doesn't change mixedness, and close vectors stay close after normalising, so the "nearby state" reading holds. The contrapositive ("pure on an open set ⇒ never lossy") also matches.

2. **FROM_WILD: NO.** The hypothesis is used only to say that one polynomial is not identically zero. The rest is standard mathematics plus the modelling assumptions:
   - Because `evap` is linear, g(φ) = Tr X² − (Tr X)² is a real polynomial on ℂⁿ ≅ ℝ²ⁿ.
   - A real polynomial that is nonzero at one point has a zero set with empty interior.
   - So "lossy somewhere ⇒ lossy on a dense set" holds for any linear map at all. The physics of information loss plays no part.

   For linear maps, `Result` is therefore the hypothesis strengthened from "some point" to "a dense set" by a routine genericity step. The quartic argument along a line is that step in disguise. The physical reading ("loss can't be confined to special states") adds nothing: under linearity, "pure on an open set ⇒ pure everywhere" is the textbook fact that a polynomial identity on an open set holds everywhere. Being needed in a non-trivial way is not enough to count as resting on the wild part. The step from hypothesis to result is generic mathematics that would work for any property cut out by a polynomial. Not worth keeping.

3. **NOVELTY: KNOWN.** The physics version is folklore. Hawking's superscattering operator $ is linear, and the literature on linear maps that preserve pure states shows that preserving purity on enough states forces unitary (or antiunitary) form. The density step is a standard fact about zero sets of real polynomials. My search for "linear superscattering map pure states to pure states on open set implies all pure states unitary polynomial identity" found no paper stating exactly this corollary. The closest result is the pure-state-preserver theorem, Φ(A) = UAU* + φ(A), in arXiv 1210.2155. With linearity, the corollary follows from that and from basic real algebraic geometry. I'd call it known or trivial rather than new.

Sources:
- [Linear maps preserving separability of pure states (arXiv 1210.2155)](https://arxiv.org/pdf/1210.2155)
- [Quantum measurements and maps preserving strict convex combinations and pure states (arXiv 1301.7551)](https://arxiv.org/pdf/1301.7551)
- [Unruh & Wald, Information loss (arXiv 1703.02140)](https://arxiv.org/abs/1703.02140)
