# Every civilisation that expands slower than light is eventually swallowed whole by a single vacuum bubble

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [052-every-civilisation-that-expands-slower-than-light-is-eventua-try3.lean](052-every-civilisation-that-expands-slower-than-light-is-eventua-try3.lean)

## Result

Setting: flat, static space, with bubbles nucleating at random (Poisson) from time 0 at rate Γ per unit four-volume. A civilisation fills a ball of radius `R + uT` at time `T`. So `R` is its initial size and `u` is the speed at which its frontier advances, in units of c. Let `P(T)` be the probability that at time `T` some single bubble covers the whole civilisation, frontier included.

1. **Doom at every speed below light.** For every `R` and every `u < 1`, however close to 1, `P(T)` tends to 1. One bubble eventually takes everything, so spreading over many colonies gives no lasting protection.
2. **A jump at light speed.** For `u ≥ 1`, `P(T)` is exactly 0 at all times. The long-run probability goes from 1 to 0 at `u = 1`, with no intermediate values.
3. **What expansion does buy.** For every `T` with `(1 - u) T ≤ 10^137` years, `P(T)` is at most 1/1000. The guaranteed safe period is therefore at least `10^137 / (1 - u)` years: ten times longer at `u = 0.9`, a million times longer at `u = 0.999999`, but never infinite below light speed. With `R = 0` and `u = 0`, this bounds the chance that one given place has been hit.

Expansion can postpone total loss by any chosen factor, yet it cannot prevent it.

## How it follows from the hypothesis

1. Walls are subluminal, so a bubble of age `t` has radius at most `t` (`radius_le`).
2. For any bubble centre `x`, the ball of radius `ρ` contains a point at distance at least `ρ + ‖x‖` from `x` (`far_point`). A bubble born at time `s` at position `x` that covers the civilisation at time `T` must therefore satisfy `s + ‖x‖ ≤ (1 - u) T` (`engulf_bound`).
3. For `u ≥ 1` no such event exists, which gives part 2 (`engulf_empty_of_fast`).
4. For `u < 1` the dangerous events lie in a space-time box of side `(1 - u) T`, with four-volume at most `10 ((1 - u) T)^4` (`engulf_le`). The claimed lifetime gives `Γ τ^4 = 1` with `τ ≥ 10^138`. The expected number of engulfing bubbles is then at most 1/1000 while `(1 - u) T ≤ 10^137`, which gives part 3 (`swallow_small`).
5. The claim that walls approach light speed is used next. Choose `c = u + (3/4)(1 - u)`, strictly between `u` and 1. After some age `A` the wall is faster than `c`, so the radius is at least `c (t - A)` (`radius_ge`).
6. Hence, for large `T`, every bubble born before time `(1 - u) T / 4` within distance 1 of the origin has overtaken the whole frontier. The four-volume of engulfing events is at least a positive constant times `T`.
7. The claim that the vacuum decays, `Γ > 0`, makes the expected number of engulfing bubbles tend to infinity. The Poisson probability of having none tends to 0, which gives part 1 (`swallow_tendsto`).

## Why the hypothesis is needed

- **Decay.** If `Γ = 0` then `P(T) = 0` for all `T`, and part 1 fails. This is `needs`.
- **Walls approaching light speed.** If wall speeds eventually stayed below some `c < 1`, a large enough civilisation expanding at speed `c` would never be engulfed by one bubble, and part 1 would fail.
- **The lifetime.** Part 3 uses the bound `τ ≥ 10^138` years. The number `10^137` comes from it.

The theorem `recovers` proves much of the wild claim back from the Result: a lower-energy state exists, `Γ > 0`, and for every `c < 1` the wall speed exceeds `c` at arbitrarily late times. It is not a full converse, because it does not recover convergence of the wall speed or the upper bound on the lifetime.

Part 2 alone needs only subluminal walls. It is included to show that the threshold in part 1 is sharp.

```lean
open MeasureTheory

/-- Three-dimensional Euclidean space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Radius of a bubble a time `t` after its nucleation: the integral of the wall speed. -/
def radius (w : World) (t : ℝ) : ℝ :=
  (∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (w.wallSpeed x)).toReal

/-- Four-volume on space-time (time, position). -/
def evMeasure : Measure (ℝ × Space) :=
  (volume : Measure ℝ).prod (volume : Measure Space)

/-- A civilisation fills the ball of radius `R + u * T` at time `T`. These are the
nucleation events (time, place), after time `0`, whose single bubble covers the
whole of that ball at time `T`. -/
def engulf (w : World) (R u T : ℝ) : Set (ℝ × Space) :=
  {q | 0 < q.1 ∧ q.1 ≤ T ∧
    ∀ y : Space, ‖y‖ ≤ R + u * T → dist y q.2 ≤ radius w (T - q.1)}

/-- Poisson probability that at time `T` at least one bubble covers the whole
civilisation of initial radius `R` and expansion speed `u`. -/
def swallowProb (w : World) (R u T : ℝ) : ℝ :=
  1 - Real.exp (-(w.Γ * (evMeasure (engulf w R u T)).toReal))

/-- (1) At every expansion speed below light, the probability of being swallowed whole
by one bubble tends to `1`. (2) At light speed or above it is always `0`.
(3) It is at most `1/1000` as long as `(1 - u) * T` is at most `10 ^ 137` years. -/
def Result (w : World) : Prop :=
  (∀ R u : ℝ, 0 ≤ R → 0 ≤ u → u < 1 →
    Filter.Tendsto (fun T : ℝ => swallowProb w R u T) Filter.atTop (nhds 1)) ∧
  (∀ R u T : ℝ, 0 ≤ R → 1 ≤ u → swallowProb w R u T = 0) ∧
  (∀ R u T : ℝ, 0 ≤ R → 0 ≤ u → (1 - u) * T ≤ (10 : ℝ) ^ 137 →
    swallowProb w R u T ≤ 1 / 1000)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**MATCH: what agrees.** The numbered parts 1 and 2, and the inequality in part 3, transcribe `Result` correctly. The flat-space, Poisson-from-time-0 setting is disclosed. The failure is in what the English adds.

**MATCH: what goes beyond Result.**
- `swallowProb` is only the probability that one single bubble covers the whole ball. `Result` says nothing about several bubbles jointly destroying the civilisation.
- The English nevertheless concludes: "Expansion can postpone total loss by any chosen factor, yet it cannot prevent it." It also calls `10^137/(1-u)` "the guaranteed safe period". Total loss is not what Lean bounds.
- The stronger reading appears to be false in the stated model:
  - For walls that quickly approach c, a given point at time T is still unconverted with probability about exp(-(π/3) Γ T^4). This holds at the frontier too, because bubbles nucleate everywhere, and it does not depend on u.
  - Take u = 0.999999 and τ = 10^139. The "safe period" is then 10^143 years, so ΓT^4 is about 10^16.
  - The expected surviving fraction is about exp(-10^16). That overwhelms the number of cells in the ball, even for microscopic cells.
  - Many overlapping bubbles therefore destroy everything within a modest multiple of τ, long before 10^143 years. Expansion delays single-bubble engulfment, not total loss.
- The same problem affects part 2. P = 0 for u ≥ 1 does not mean survival, and the English never warns the reader of this.
- The headline "Every civilisation that expands slower than light" is also too broad. Lean covers only balls of radius R + uT with constant u < 1. A frontier that is always subluminal but whose speed tends to 1 is not covered. For example, a frontier lagging light by a bounded distance has only a bounded four-volume of engulfing events, so its probability need not tend to 1.

**Possible repair.** Replace "total loss" and "safe period" with "engulfment by one single bubble". State that multi-bubble destruction is not bounded and happens on the timescale τ regardless of u. Restrict the headline to constant speed.

**FROM_WILD: reasons for YES.**
- Part 1 fails if Γ = 0, and it also needs wall speeds that come arbitrarily close to 1. Neither follows from the `World` modelling fields. Both are used in the argument, and `recovers` gets them back from `Result`.
- Part 3 uses the lifetime lower bound quantitatively.

**FROM_WILD: weaknesses.**
- Part 2 uses only causality.
- Part 3 is an upper bound that also holds for a stable vacuum.
- The lower-energy state is not used independently, since Γ > 0 already implies it through `stable_noDecay`.
- The upper bound τ ≤ 10^140 is not needed.
- The mathematics is elementary: a Poisson process with positive rate and a four-volume growing without bound.

**Physics caveat.** Flat static space is a poor model at 10^139 years. With a persistent cosmological constant, regions separate beyond each other's horizons and one bubble cannot cover them all. Part 1 therefore should not be read as a prediction for our universe.

**NOVELTY: searches.** I searched for:
- vacuum decay with an expanding civilisation or near-light-speed colonisation
- outrunning a bubble wall, and a single bubble engulfing a civilisation
- Guth–Weinberg percolation and false-vacuum survival probability
- space colonisation, existential risk and vacuum decay (Olson, Ord, Sandberg)
- follow-ups to Kashyap–Mondal–Sen–Verma

I did not find the sharp threshold at u = 1 or the 1/(1-u) scaling for single-bubble engulfment.

**NOVELTY: closest prior work.**
- Kashyap, Mondal, Sen, Verma, "Surviving in a Metastable de Sitter Space-Time" (JHEP 2015): https://arxiv.org/abs/1506.00772. It studies how spreading out raises collective life expectancy against vacuum bubbles, and notes that one early bubble probably destroys all the objects. Its abstract says the analysis extends to general trajectories and FRW space-times. The readable copy I reached (https://ar5iv.labs.arxiv.org/html/1506.00772) was cut off in Section 3.2, so I could not check whether the later sections contain a flat-space or moving-observer version.
- Olson, on expanding civilisations as geometrically similar to bubble nucleation: https://arxiv.org/pdf/1411.4359. I saw this only in search results.
- Source of the hypothesis: https://arxiv.org/abs/1707.08124

NOT FOUND therefore means this exact statement did not turn up. The ingredients and the general question are known.

**Verdict.** Do not keep it as written. The Lean result is acceptable but modest, and the English sells a single-bubble statement as protection against total loss.
