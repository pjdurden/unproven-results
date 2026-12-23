# A metastable vacuum has a tunnelling exit point, is certain to decay, and has almost certainly survived so far

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [052-a-metastable-vacuum-has-a-tunnelling-exit-point-is-certain-t-try3.lean](052-a-metastable-vacuum-has-a-tunnelling-exit-point-is-certain-t-try3.lean)

## Result
Let S(T) = exp(-Γ T⁴) be the survival probability: the chance that no bubble has nucleated in a past light-cone four-volume of about T⁴. Every world satisfying the hypothesis has three properties:

1. **Exit point.** If the potential V is continuous, there is a field value ψ ≠ v with V(ψ) = V(v). This point has exactly the false-vacuum energy and lies on the far side of the barrier. After tunnelling through the barrier, the field comes out there.
2. **Certain doom.** S(T) → 0 as T → ∞. With unlimited time, the probability that the vacuum survives is zero.
3. **Survival so far.** For every T from 0 up to 1.4·10¹⁰ years (the age of the universe), S(T) > 1 - 10⁻⁵⁰⁰.

## How it follows from the hypothesis
1. **Exit point (uses metastability).** The hypothesis gives some φ with V(φ) < V(v). Because v is a local minimum, there is an ε > 0 with V(v) ≤ V(y) whenever |y - v| < ε.
   - Pick u strictly between v and φ, at a distance δ ≤ min(ε/2, |φ - v|/2) from v. Then V(φ) < V(v) ≤ V(u).
   - The intermediate value theorem on the interval between u and φ gives a ψ in that interval with V(ψ) = V(v).
   - That interval does not contain v, so ψ ≠ v.
2. **Certain doom (uses Γ > 0).** Since Γ > 0 and T⁴ → ∞, Γ T⁴ → ∞. Composing with exp(-x) → 0 gives S(T) → 0.
3. **Bound on Γ (uses the lifetime window).** First a general lemma: if g ≥ 0, 0 ≤ B ≤ τ and g τ⁴ = 1, then g B⁴ ≤ 1. With B = 10¹³⁸ this gives Γ · (10¹³⁸)⁴ ≤ 1.
4. **Survival so far.**
   - General lemma: if 0 ≤ T ≤ A, P > 0, Q > 1 and g · (A⁴ P Q) ≤ 1, then g T⁴ < 1/P. Since exp(-x) ≥ 1 - x, this gives exp(-g T⁴) ≥ 1 - g T⁴ > 1 - 1/P.
   - Rewriting exponents (138·4 = 11·4 + 500 + 8) gives (10¹³⁸)⁴ = (10¹¹)⁴ · 10⁵⁰⁰ · 10⁸. So the lemma applies with A = 10¹¹, P = 10⁵⁰⁰ and Q = 10⁸.
   - Finally, 1.4·10¹⁰ ≤ 10¹¹.

## Why the hypothesis is needed
Each clause comes from a different part of the claim:
- The exit point comes from the lower-energy state.
- Certain doom comes from Γ > 0.
- Near-certain survival so far comes from the lifetime window of 10¹³⁸ to 10¹⁴⁰ years.

The `needs` witness satisfies every structural axiom (the toy potential and a subluminal wall) but has Γ = 0. In that world S(T) = 1 for all T, so S(T) does not tend to 0 and Result fails.

```lean
/-- Probability that no true-vacuum bubble has nucleated in a past light-cone
four-volume of order `T⁴` (T in years). -/
def survival (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

/-- Age of the universe, rounded up: 1.4·10¹⁰ years. -/
def ageBound : ℝ := 14 * 10 ^ 9

/-- The probability 10⁻⁵⁰⁰. -/
def tinyProb : ℝ := 1 / 10 ^ 500

/-- (1) a continuous potential has a tunnelling exit point `ψ ≠ v` at the false-vacuum
energy; (2) survival probability tends to zero; (3) over the age of the universe
survival probability exceeds `1 - 10⁻⁵⁰⁰`. -/
def Result (w : World) : Prop :=
  (Continuous w.V → ∃ ψ : ℝ, ψ ≠ w.v ∧ w.V ψ = w.V w.v) ∧
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  ∀ T : ℝ, 0 ≤ T → T ≤ ageBound → 1 - tinyProb < survival w T
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:56:4: error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
Proof.lean:44:0: error: linter Lean.Linter.constructorNameAsVariable failed: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
Proof.lean:96:20: error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information

