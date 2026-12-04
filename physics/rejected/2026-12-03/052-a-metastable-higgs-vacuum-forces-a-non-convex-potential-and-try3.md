# A metastable Higgs vacuum forces a non-convex potential and fewer than 10^-500 expected bubbles in our past

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try3.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try3.lean)

## Result
For any World that satisfies the hypothesis:

1. **The potential is not convex.** The Higgs effective potential `V` is not a convex function of the field value. In field theory the exact effective potential is a Legendre transform, and a Legendre transform is always convex. So a potential with this metastability cannot be that exact object. It has to be the perturbative, RG-improved potential.
2. **Almost certainly, no bubble has formed in our past.** Take a past light-cone four-volume T⁴ with T = 14 × 10⁹ years, a rounded-up age of the universe. The hypothesis sets the scale at one expected bubble per four-volume τ⁴. On that scale, the expected number of bubbles nucleated in this region is Γ·T⁴, and that number is below 10^-500.

## How it follows from the hypothesis
1. The hypothesis gives a field value φ with V(φ) < V(v). The World structure says v is a local minimum of V within some radius ε.
2. Suppose V were convex. Take the point y = (1−t)v + tφ, where t = min(1/2, ε/(2(|φ−v|+1))). Then |y − v| = t|φ − v| < ε, so V(v) ≤ V(y).
3. Convexity gives V(y) ≤ (1−t)V(v) + tV(φ). Since t > 0 and V(φ) < V(v), this is strictly less than V(v). That contradicts step 2, so V is not convex.
4. The hypothesis gives τ with Γτ⁴ = 1 and τ ≥ 10¹³⁸. Since 10¹³⁸ ≥ 0, raising both sides to the fourth power gives (10¹³⁸)⁴ ≤ τ⁴.
5. Write x = 10. Then (14x⁹)⁴·x⁵⁰⁰ = 38416·x⁵³⁶ and (x¹³⁸)⁴ = x¹⁶·x⁵³⁶. Also 38416 < 10⁵ ≤ x⁵ ≤ x¹⁶. So (14·10⁹)⁴·10⁵⁰⁰ < (10¹³⁸)⁴ ≤ τ⁴. Multiplying by Γ > 0 gives Γ·(14·10⁹)⁴·10⁵⁰⁰ < Γτ⁴ = 1. Dividing by 10⁵⁰⁰ gives Γ·T⁴ < 10^-500.

## Why the hypothesis is needed
Part 1 depends on the wild claim that a lower state exists. Nothing in a World stops the potential from being convex. For example, it could be constant, with Γ = 0. For a convex potential, every local minimum is a global minimum. So the claim that the electroweak vacuum is metastable is exactly what rules out convexity. In the counterexample below, V is constant and therefore convex, and Result fails.

Part 2 depends on the lifetime band. The World structure only says Γ ≥ 0 and gives no upper bound on Γ. Without τ ≥ 10¹³⁸, Γ could be of order 1, and then Γ·T⁴ would be enormous.

```lean
/-- (i) The Higgs effective potential is not convex, and (ii) the expected number of
true-vacuum bubbles nucleated in a past light-cone four-volume `T⁴`, with `T = 14 × 10⁹`
years (a rounded-up age of the universe), is below `10⁻⁵⁰⁰`. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧ w.Γ * ((14 : ℝ) * 10 ^ 9) ^ 4 < 1 / (10 : ℝ) ^ 500
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:48:35: error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
Proof.lean:37:0: error: linter Lean.Linter.constructorNameAsVariable failed: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
Proof.lean:55:13: error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
Proof.lean:50:0: error: linter Lean.Linter.constructorNameAsVariable failed: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
Proof.lean:64:4: error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information

