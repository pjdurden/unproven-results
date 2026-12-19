# A metastable Higgs vacuum: eventual decay is certain, decay within our cosmic four-volume has probability below 10^-500, and the warning time becomes a vanishing fraction of the wait

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-eventual-decay-is-certain-decay-wi-try2.lean](052-a-metastable-higgs-vacuum-eventual-decay-is-certain-decay-wi-try2.lean)

## Result
Suppose the vacuum-decay hypothesis holds in a world `w`. Then all three of the following are true:

1. **Decay is certain eventually.** Model bubble nucleation as a Poisson process with rate `Γ`. A spacetime region of four-volume `X` then survives with probability `exp(-Γ X)`. This probability tends to 0 as `X → ∞`, so no region survives forever.
2. **It is very unlikely here and now.** Take a region `10^11` years long and `(10^11` light-years`)^3` in spatial volume. This is larger than our whole past light cone. It survives with probability at least `1 - 10^-500`.
3. **There is effectively no warning.** A distant observer sees the light from a nucleation event first and the bubble wall some time later. Sample the wall speed once a year and define the lag after `n` years as one minus the average speed over those years. The lag is the warning time as a fraction of the elapsed time, and it tends to 0.

## How it follows from the hypothesis
1. Since `Γ > 0`, `Γ X` tends to `+∞` as `X` grows, so `-Γ X` tends to `-∞`. Because `exp` tends to 0 at `-∞`, `exp(-Γ X) → 0`.
2. The hypothesis gives `τ ≥ 10^138`. So `τ^4 ≥ (10^138)^4`. With `Γ τ^4 = 1` and `Γ ≥ 0`, this gives `Γ (10^138)^4 ≤ 1`.
3. Since `10^8 ≥ 1`, we have `Γ (10^11)^4 10^500 ≤ Γ (10^11)^4 10^500 10^8`. The right side equals `Γ (10^138)^4`, because the exponents add up the same way: `44 + 500 + 8 = 552 = 4·138`. So `Γ (10^11)^4 ≤ 10^-500`.
4. The inequality `1 + x ≤ e^x` with `x = -Γ (10^11)^4` gives survival probability at least `1 - Γ (10^11)^4`, which is at least `1 - 10^-500`.
5. The wall speed tends to 1 in continuous time, so it also tends to 1 along whole-number years. The running average of a convergent sequence (its Cesàro mean) converges to the same limit. So the average speed tends to 1 and the lag tends to 0.

## Why the hypothesis is needed
Consider the toy world that has a lower state but `Γ = 0`, so decay never happens. There `exp(-Γ X) = 1` for every `X`. It never tends to 0, so part 1 of Result fails.

Each part of Result uses a different piece of the hypothesis:
- **Part 1** needs `Γ > 0`. A lower state existing is not enough.
- **Part 2** needs the lower bound on the lifetime `τ`.
- **Part 3** needs the wall speed to approach 1. Staying below light speed is not enough.

```lean
/-- Poisson survival probability of a spacetime region of four-volume `X` (yr⁴). -/
def survival (w : World) (X : ℝ) : ℝ := Real.exp (-(w.Γ * X))

/-- Warning-time fraction after `n` years: one minus the running average of the
(yearly sampled) wall speed. -/
def lagFraction (w : World) (n : ℕ) : ℝ :=
  1 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w.wallSpeed (i : ℝ)

/-- Decay is eventually certain, yet a region larger than our past light cone survives
with probability at least `1 - 10^-500`, and the warning before the wall arrives becomes
a vanishing fraction of the elapsed time. -/
def Result (w : World) : Prop :=
  Filter.Tendsto (survival w) Filter.atTop (nhds 0) ∧
  (1 : ℝ) - 1 / (10 : ℝ) ^ 500 ≤ survival w (((10 : ℝ) ^ 11) ^ 4) ∧
  Filter.Tendsto (lagFraction w) Filter.atTop (nhds 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The three conjuncts mostly line up with the English. Part 1 is exp(−ΓX) → 0, part 2 is survival ≥ 1 − 10⁻⁵⁰⁰, part 3 is the yearly Cesàro lag → 0. But the English adds things Result does not contain:
  - It says the region (10¹¹ yr)·(10¹¹ ly)³ is "larger than our whole past light cone". That is an outside claim, not part of Result.
  - It reads lagFraction as "the warning time as a fraction of the elapsed time". That reading needs a picture of the observer, the light signal and the wall path that is not in the formal statement. lagFraction is only one minus the average of the wall speed sampled once a year.
  - The headline says the decay probability is "below" 10⁻⁵⁰⁰. Result proves "at most".
  - Since I'm told to answer NO when unsure, I answer NO.
- **FROM_WILD:** NO. None of the wild part is used.
  - The existence of a lower state (∃φ, V φ < V v) plays no role anywhere.
  - Part 1 needs only Γ > 0 plus the limit of exp at −∞.
  - Part 2 just takes the assumed number τ ≥ 10¹³⁸ and does exponent arithmetic with 1 + x ≤ eˣ. Lifetime 10¹³⁸ years means decay in a region of about 10⁴⁴ yr⁴ is unlikely. That is a restatement of what a lifetime is, not a consequence of metastability.
  - Part 3 is the Cesàro mean theorem applied to an assumed limit, wallSpeed → 1.
  - So Result is known mathematics applied to numbers and limits that the hypothesis simply declares. The "why it's needed" section shows each conjunct reads off one assumed input. That is decorative use. The Higgs potential V and the condition that v is a local minimum are never touched.
- **NOVELTY:** KNOWN. Two points are textbook vacuum-decay material:
  - The wall approaches c, so there is essentially no warning (Coleman–De Luccia).
  - Survival of our past light cone is guaranteed given an astronomically long lifetime.
  - Andreassen–Frost–Schwartz (arXiv:1707.08124) and reviews of Higgs-metastability cosmology state both.
- **Search:** "Andreassen Frost Schwartz vacuum decay probability past light cone 10^139 years bubble no warning".
  - The search did not surface the AFS paper itself, so I did not confirm the 10¹³⁹-year figure from it.
  - A LessWrong summary of AFS covers the no-warning point.
  - A metastability-cosmology review gives the argument that a bubble in our past light cone would already have reached us.
- **Verdict:** not worth keeping. It is a trivial unpacking of numbers that the hypothesis puts in by hand.

Sources:
- [Destroying the universe: how hard can it be (LessWrong)](https://www.lesswrong.com/posts/EvJ2fMzLQLvYooumu/destroying-the-universe-how-hard-can-it-be)
- [Cosmological Aspects of Higgs Vacuum Metastability, arXiv:1809.06923](https://arxiv.org/pdf/1809.06923)
- [Eternal Inflation, Bubble Collisions…, arXiv:0901.0007](https://arxiv.org/pdf/0901.0007)
- [Andreassen–Frost–Schwartz, arXiv:1707.08124](https://arxiv.org/abs/1707.08124)
