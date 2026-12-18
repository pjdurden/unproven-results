# A metastable Higgs vacuum: the potential cannot be convex, decay is eventually certain, yet a 10^11-year region has decay odds below 10^-500

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-the-potential-cannot-be-convex-dec-try3.lean](052-a-metastable-higgs-vacuum-the-potential-cannot-be-convex-dec-try3.lean)

## Result
Take any world where the Andreassen, Frost and Schwartz picture holds. Three things follow.

1. **The potential is not convex.** The effective Higgs potential `V` cannot be convex on the whole field line. A convex potential cannot hold a metastable vacuum, whatever its other details are.
2. **Decay so far is very unlikely.** Take a spacetime box of four-volume `(10^11)^4` yr·ly³. It is 10^11 years long and (10^11 light-years)³ in space, so it contains our whole past light cone. The Poisson probability that at least one true-vacuum bubble formed in this box is `1 - exp(-Γ·10^44)`. That probability is below 10^-500.
3. **Decay is eventually certain.** The probability that a four-volume `t^4` survives is `exp(-Γ t^4)`. It tends to 0 as `t → ∞`.

## How it follows from the hypothesis
1. **Not convex.** The hypothesis gives a field value `φ` with `V φ < V v`, and our vacuum `v` is a local minimum. Mathlib proves that a local minimum of a convex function on all of ℝ is a global minimum. Convexity would then give `V v ≤ V φ`, which contradicts `V φ < V v`.
2. **Comparing the box with the lifetime.** The numbers alone give `(10^11)^4 · 10^500 = 10^544 < 10^552 = (10^138)^4`.
3. **Bound on the expected bubble count.** Let `A` be the box volume, `K = 10^500` and `c = 10^138`. The hypothesis gives `c ≤ τ` and `Γ τ^4 = 1`. Raising to the fourth power keeps the order, so `c^4 ≤ τ^4`. Since `Γ > 0`, `Γ·A·K < Γ·c^4 ≤ Γ τ^4 = 1`.
4. **Bound on the decay probability.** Apply `x + 1 ≤ e^x` at `x = -Γ·A`. This gives `1 - exp(-Γ·A) ≤ Γ·A`. Multiply by `K` and use step 3.
5. **Eventual certainty.** Since `Γ > 0`, `Γ t^4 → ∞` as `t → ∞`. Composing with `exp(-x) → 0` shows the survival probability tends to 0.

## Why the hypothesis is needed
- **A world where the result fails.** Take the toy world with `Γ = 0`, which the frozen structure allows. Its survival probability is always `exp(0) = 1`, which does not tend to 0. So Result fails there.
- **What each part needs:**
  - Eventual certainty needs tunnelling at a strictly positive rate (`0 < Γ`).
  - The 10^-500 bound needs the lifetime to be about 10^139 years. A world with a large Γ breaks it.
  - Non-convexity needs the lower-energy state. A convex `V` such as `(φ-1)²` breaks it.
- **Wall speed plays no role.** None of the three parts uses the wall-speed clause.

```lean
/-- Four-volume (yr · ly³) of a box 10^11 yr by (10^11 ly)³, which contains our whole
past light cone. -/
def boxVolume : ℝ := ((10 : ℝ) ^ 11) ^ 4

/-- A metastable world: the Higgs potential is not convex; the Poisson probability that a
bubble nucleated in the 10^11-year box is below 10^-500; and survival of a four-volume t^4
has probability tending to zero. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  (1 - Real.exp (-(w.Γ * boxVolume))) * (10 : ℝ) ^ 500 < 1 ∧
  Filter.Tendsto (fun t : ℝ => Real.exp (-(w.Γ * t ^ 4))) Filter.atTop (nhds 0)
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:24:80: error: unsolved goals
⊢ 100000000000000000000000000000000000000000000 * 10 ^ 500 <
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

