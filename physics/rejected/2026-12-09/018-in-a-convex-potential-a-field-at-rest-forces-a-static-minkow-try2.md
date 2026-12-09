# In a convex potential a field at rest forces a static Minkowski universe

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [018-in-a-convex-potential-a-field-at-rest-forces-a-static-minkow-try2.lean](018-in-a-convex-potential-a-field-at-rest-forces-a-static-minkow-try2.lean)

## Result
Take any world whose scalar potential V is convex on field space and whose cosmological solution keeps the fields at rest, so that φ(t) = φ(0) for all t. Then three things hold:

- the Hubble rate is zero at all times,
- the vacuum energy at the resting point is exactly zero,
- V is non-negative everywhere on field space.

So a convex potential cannot support a static expanding universe. This includes a pure cosmological constant, and a positive constant plus any convex term. The only static cosmology it allows is flat Minkowski space sitting at a zero-energy global vacuum. Any accelerated expansion in such a theory has to come from fields that are moving.

## How it follows from the hypothesis
1. **Klein–Gordon gives a critical point.** The fields are constant in time, so their first and second time derivatives vanish. The Klein–Gordon equation then reduces to ∂ᵢV(φ(0)) = 0 for every i (`static_grad`).
2. **All partial derivatives vanishing means the whole gradient vanishes.** Every vector is the sum of vᵢ·eᵢ over the basis vectors eᵢ, so a linear functional that is zero on every eᵢ is zero (`clm_zero_of_single`). Hence fderiv V (φ(0)) = 0.
3. **For a convex function, a critical point is a global minimum** (`convex_crit_min`). Restrict V to the line s ↦ p + s(x − p). Its derivative at s = 0 is 0. Convexity bounds the difference quotient: s⁻¹(V(p + s(x − p)) − V(p)) ≤ V(x) − V(p) for 0 < s < 1. Letting s → 0⁺ gives 0 ≤ V(x) − V(p).
4. **The hypothesis gives V(φ(0)) ≤ 0.** A global minimum is a local minimum. If V(φ(0)) were positive, φ(0) would be a metastable de Sitter vacuum, which the hypothesis forbids.
5. **Friedmann gives H = 0.** With zero kinetic energy the constraint reads 3Mpl²H(t)² = V(φ(0)). This is ≤ 0, and Mpl > 0, so H(t)² ≤ 0 and therefore H(t) = 0 for every t.
6. **Zero vacuum energy and V ≥ 0.** Putting H = 0 back into Friedmann gives V(φ(0)) = 0. Since φ(0) is a global minimum (step 3), V ≥ 0 everywhere.

## Why the hypothesis is needed
Without the hypothesis, the standard cosmological-constant world is a counterexample. Take n = 0, V ≡ 3, Mpl = 1, H ≡ 1 and φ ≡ 0. This is a static de Sitter universe. The constant potential is convex, the fields are at rest, and the Friedmann constraint 3 = 0 + 3 holds. Yet H = 1 ≠ 0, so `Result` fails.

What rules this case out is exactly the forbidden positive minimum. Everything else in the proof is standard calculus or uses the Klein–Gordon and Friedmann equations.

```lean
/-- In a convex potential, a cosmology whose fields stay at rest must be static Minkowski:
the Hubble rate vanishes for all time, the resting point has zero vacuum energy, and the
potential is non-negative on all of field space. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V → (∀ t, w.φ t = w.φ 0) →
    (∀ t, w.H t = 0) ∧ w.V (w.φ 0) = 0 ∧ ∀ x, 0 ≤ w.V x
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The headline says "take any world" with a convex potential, but Result is only proved under the Hypothesis, and the sentence "a convex potential cannot support a static expanding universe" leaves that condition out. The English's own counterexample (V ≡ 3, H = 1) is a convex potential with fields at rest that does expand. So, as written, the English claims more than Result says. "Any accelerated expansion … has to come from fields that are moving" is also a looser restatement than the formal claim, which says nothing about acceleration.
- **FROM_WILD:** The hypothesis is used only in a trivial, instantiated way. The modelling assumptions plus routine calculus do almost all the work:
  - Klein–Gordon with constant fields forces ∇V = 0. That is just the standard fact that a field at rest sits at an extremum.
  - For a convex function, a critical point is a global minimum. This is textbook convex analysis.
  - Friedmann with zero kinetic energy gives 3Mpl²H² = V. This already rules out V < 0.

  The one remaining case, V(p) > 0 at a minimum, is a de Sitter vacuum, and the hypothesis is applied to exclude exactly that case. So Result is just "no dS minimum ⇒ no static dS solution at a minimum": a special case of the hypothesis. The convexity assumption is only there to turn a critical point into a minimum so the hypothesis can apply. The conjecture's actual content (that dark energy must roll, the |∇V| ≥ c·V/Mpl bound, evidence from string compactifications) is never used.
- **NOVELTY:** That a static solution needs ∇V = 0, and that the de Sitter conjecture rules out such static solutions when V > 0, is stated directly in the literature. Andriot, Cribiori and Erkinger note that ∇V = 0 gives a static solution and that the conjecture rules out any such de Sitter one. Conlon's strong form forbids critical points of any kind at positive V. The convexity step is standard. My search found no paper that states the convex-potential version on its own, but that version is an immediate corollary of known results and has no independent content. Verdict: not worth keeping.

Sources:
- [arXiv:1806.08362 (Obied–Ooguri–Spodyneiko–Vafa)](https://arxiv.org/abs/1806.08362)
- [Andriot–Cribiori–Erkinger, JHEP07(2020)162](https://link.springer.com/content/pdf/10.1007/JHEP07(2020)162.pdf)
- [Conlon, arXiv:1808.05040](https://arxiv.org/pdf/1808.05040)
- [Olguin-Tejo et al., arXiv:1811.05463](https://arxiv.org/pdf/1811.05463)
