# A metastable Higgs vacuum has a nonconvex potential, decay that is certain but negligible over 10^11 years, and walls that eventually exceed 0.99c

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-has-a-nonconvex-potential-decay-th-try1.lean](052-a-metastable-higgs-vacuum-has-a-nonconvex-potential-decay-th-try1.lean)

## Result
Suppose the hypothesis holds for a World. Then four things follow:

1. The Standard Model effective potential `V` is not convex on the real line.
2. The tunnelling rate `Γ` is strictly positive, so decay will happen eventually.
3. Take the expected number of bubbles nucleated in a spacetime four-volume of (10^11 years)^4. That region is roughly seven times the present age of the Universe on each side. The expected number is still at most 10^-508.
4. There is a time `T` after which every nucleated true-vacuum bubble wall moves faster than 0.99c.

## How it follows from the hypothesis
1. **Nonconvexity.** The World structure says our vacuum `v` is a local minimum of `V`. The hypothesis gives a field value `φ` with `V φ < V v`. If `V` were convex on the real line, Mathlib's `IsMinOn.of_isLocalMin_of_convex_univ` would make that local minimum a global one, so `V v ≤ V φ`. That contradicts `V φ < V v`.
2. **Positive rate.** `0 < Γ` is taken directly from the hypothesis.
3. **Tiny expected count.** The hypothesis gives a lifetime `τ` with `Γ τ^4 = 1` and `τ ≥ 10^138`.
   - Monotonicity of the fourth power gives `(10^138)^4 ≤ τ^4`.
   - Since `Γ ≥ 0`, multiplying both sides by `Γ` gives `Γ (10^138)^4 ≤ Γ τ^4 = 1`.
   - Using the exponent laws, `(10^11)^4 · 10^508 = 10^552 = (10^138)^4`. So `Γ (10^11)^4 · 10^508 ≤ 1`.
4. **Wall speed.** The hypothesis says `wallSpeed → 1`. The open set `(0.99, ∞)` is a neighbourhood of 1, so `wallSpeed t` eventually lies in it. `Filter.eventually_atTop` turns this into an explicit threshold `T`.

## Why the hypothesis is needed
Take the toy World in which `V(φ) = (φ-1)^2 - (φ-1)^4`, `v = 1` is a local minimum, and the walls approach light speed, but `Γ = 0`. All the structural assumptions hold. The Result fails because `0 < Γ` is false. Each part depends on a different piece of the claim:

- Positivity of the rate comes only from metastability.
- Nonconvexity needs a state below our vacuum. A convex potential with a local minimum has no such state.
- The bound of 10^-508 needs the lower bound on the lifetime.
- The 0.99c threshold needs the walls to accelerate to light speed. Causality alone only says each wall is slower than light.

```lean
/-- Consequences of a metastable electroweak vacuum: the SM potential is not convex,
decay is certain (`Γ > 0`), yet the expected number of bubbles nucleated in a
four-volume of `(10^11 yr)^4` is at most `10^-508`, and nucleated walls eventually
move faster than `0.99 c`. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  0 < w.Γ ∧
  w.Γ * ((10 : ℝ) ^ 11) ^ 4 * (10 : ℝ) ^ 508 ≤ 1 ∧
  ∃ T : ℝ, ∀ t, T ≤ t → (99 : ℝ) / 100 < w.wallSpeed t
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Each English clause lines up with a conjunct of `Result`:
  - "Nonconvex potential" is `¬ ConvexOn ℝ univ V`.
  - "Decay is certain" is `0 < Γ`. Reading Γ > 0 as "certain" is the hypothesis's own reading, not something extra.
  - "Negligible over 10^11 yr" is `Γ·(10^11)^4·10^508 ≤ 1`.
  - "Walls eventually exceed 0.99c" is the ∃T clause.
  - The aside that 10^11 yr is about 7 times the age of the Universe is correct (10^11 / 1.38×10^10 ≈ 7.2).
  - The English does not overclaim.
- **From the wild part: no.** Every conjunct of `Result` is a restatement or a trivial weakening of the hypothesis, plus textbook facts:
  - `0 < Γ` is copied straight from the hypothesis.
  - The 10^-508 bound is the hypothesis's lower bound τ ≥ 10^138 raised to the fourth power, with 4·138 = 44 + 508 = 552. This is only rewriting exponents. The figure "10^-508" looks like a result but is just the lifetime bound repackaged.
  - The 0.99c threshold is the definition of `Tendsto … (nhds 1)` applied to one particular neighbourhood.
  - Nonconvexity follows from "a convex function's local minimum is global" (Mathlib's `IsMinOn.of_isLocalMin_of_convex_univ`), together with the modelling assumption `v_localMin` and the existence of some φ with V φ < V v. "False vacuum ⇒ nonconvex potential" is elementary and is what "false vacuum" means.
  - The physics content (the actual SM running, instanton action, prefactor, the 10^139 figure) never enters. `V`, `Γ` and `wallSpeed` are free parameters, and the `sat` witness is a toy quartic. The theorem amounts to "if Γτ⁴ = 1 with τ ∈ [10^138, 10^140] and v is a non-global local min, then the obvious corollaries hold". The `notAlways` counterexample only shows that `0 < Γ` is not already in the structure, which is trivial.
- **Novelty.** The lifetime of about 10^139 yr comes from Andreassen–Frost–Schwartz. Their 95% lower bound is over 10^58 yr. Their decay rate gives a negligible probability over cosmological times, which is the content of the 10^-508 conjunct. The search didn't cover wall speed, but walls approaching c is the standard Coleman–De Luccia picture in the vacuum-decay literature. Nothing here is new.
- **Verdict:** not worth keeping. It is a decorative wrapper around the hypothesis, with no physics derived.
- **Searches:** one standard web search, "Andreassen Frost Schwartz scale invariant instantons lifetime standard model vacuum 10^139 years bubble wall speed of light".

Sources:
- [arXiv:1707.08124](https://arxiv.org/abs/1707.08124v2)
- [ar5iv version](https://ar5iv.arxiv.org/html/1707.08124)
- [Harvard HETG: The Complete Lifetime of the Standard Model](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model)
- [Andreassen–Frost–Schwartz PRL 117, 231601](https://link.aps.org/accepted/10.1103/PhysRevLett.117.231601)
