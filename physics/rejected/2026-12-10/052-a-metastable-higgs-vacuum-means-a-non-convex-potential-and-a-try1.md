# A metastable Higgs vacuum means a non-convex potential and a negligible chance of decay so far

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-means-a-non-convex-potential-and-a-try1.lean](052-a-metastable-higgs-vacuum-means-a-non-convex-potential-and-a-try1.lean)

## Result
Take any world that satisfies the hypothesis. Two things follow:

1. The Standard Model effective Higgs potential `V` is not a convex function of the field.
2. The expected number of true-vacuum bubbles in a four-volume the size of the universe's history so far is below 10^-500. That four-volume is T⁴, where T = 1.4 × 10^10 years is the age of the universe. The expected count is Γ T⁴.

So the potential must have a barrier between our vacuum and the lower state. Also, the fact that we have survived until now is no evidence against metastability.

## How it follows from the hypothesis
1. The hypothesis gives a field value φ with V(φ) < V(v). The world's structure says v is a local minimum of V.
2. Mathlib's `IsMinOn.of_isLocalMin_of_convex_univ` says that a local minimum of a convex function on all of ℝ is a global minimum. If V were convex, then V(v) ≤ V(φ), which contradicts step 1. So V is not convex.
3. Lemma `key2` works for any reals. Suppose 0 ≤ c ≤ A, 0 < g, 0 ≤ B ≤ τ, 0 < E, A⁴ E < B⁴ and g τ⁴ = 1. Then c⁴ ≤ A⁴ and B⁴ ≤ τ⁴. These give c⁴ E < τ⁴, and multiplying by g gives g c⁴ E < 1, so g c⁴ < 1/E.
4. Apply `key2` with c = T, A = 10^11 (since T < 10^11), g = Γ, B = 10^138, E = 10^500. The hypothesis supplies Γ > 0, a lifetime τ with Γ τ⁴ = 1, and τ ≥ 10^138.
5. The remaining condition is (10^11)⁴ · 10^500 < (10^138)⁴. The exponent laws `pow_mul` and `pow_add` rewrite it as 10^544 < 10^552, which holds because 10 > 1 and 544 < 552.

## Why the hypothesis is needed
Part 1 needs a state lower than our vacuum. A local minimum on its own does not rule out convexity.

Part 2 needs the lifetime bound. The world's structure allows a non-convex potential together with any nonnegative Γ. One allowed world has the toy double-well potential and Γ = 1 yr⁻⁴. In that world Γ T⁴ ≥ 1, far above the bound. Lemma `notResult` shows that any world with Γ ≥ 1 breaks the Result, and `needs` applies it to this world.

```lean
/-- Approximate age of the Universe, in years. -/
def cosmicAge : ℝ := 14 * 10 ^ 9

def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧ w.Γ * cosmicAge ^ 4 < 1 / (10 : ℝ) ^ 500
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:43:13: error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
Proof.lean:53:11: error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information

