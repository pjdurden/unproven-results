# A light-speed bubble wall leaves distant observers a vanishing fraction of warning

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [052-a-light-speed-bubble-wall-leaves-distant-observers-a-vanishi-try2.lean](052-a-light-speed-bubble-wall-leaves-distant-observers-a-vanishi-try2.lean)

## Result
Let R(n) be the distance the true-vacuum bubble wall has covered n years after nucleation, computed by adding its speed sampled once per year: R(n) = Σ_{k<n} wallSpeed(k), in light-years.

1. **Arrival with vanishing relative warning.** Fix any ε > 0. There is a distance D such that the wall reaches every observer at distance d ≥ D within (1+ε)·d years of nucleation. That observer's first light signal from the nucleation event arrives after d years. So the warning time, meaning the gap between the light signal and the wall, is less than ε·d. Every place is eventually reached.
2. **Never faster than light.** Any observer at distance d > 0 that the wall has reached by year n satisfies d < n. The wall never overtakes the light signal.

Together: the warning is always positive, but as a share of the light travel time it goes to zero.

## How it follows from the hypothesis
1. The hypothesis says the wall speed tends to 1. Restricting to whole years, the sequence wallSpeed(k) also tends to 1.
2. A Cesàro mean has the same limit as the sequence it averages (Mathlib `Filter.Tendsto.cesaro`). So the average speed R(n)/n tends to 1.
3. Given ε > 0, set a = (2+ε)/(2(1+ε)). Then a < 1 and a(1+ε) = 1+ε/2. Because the average speed tends to 1, there is an N with R(n) > a·n for all n ≥ N.
4. Take D = max(2/ε, N+2). For d ≥ D, let n = ⌊(1+ε)d⌋. Then n ≤ (1+ε)d, n > (1+ε)d − 1 ≥ N+1, and n > 0.
5. This gives R(n) > a·n ≥ a((1+ε)d − 1) = (1+ε/2)d − a. Since a < 1 ≤ εd/2, this is at least d. So the wall has reached distance d by year n ≤ (1+ε)d.
6. Causality: every sampled speed is below 1. So for n ≥ 1, R(n) < n, and R(0) = 0. If d ≤ R(n) with d > 0, then n ≥ 1 and d < n.

## Why the hypothesis is needed
Part 1 depends on the claim that the wall reaches the speed of light. Take a World with the same toy potential, Γ = 0 and a wall that never moves (wallSpeed ≡ 0). All the World axioms hold. But R(n) = 0 for every n, so no observer at distance ≥ 1 is ever reached, and Result fails. A wall that settled at any terminal speed below 1 would also break part 1: the warning would grow in proportion to d.

```lean
/-- Distance (light-years) covered by the bubble wall after `n` years, from its speed sampled yearly. -/
def radius (w : World) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, w.wallSpeed k

def Result (w : World) : Prop :=
  (∀ ε > 0, ∃ D : ℝ, ∀ d ≥ D, ∃ n : ℕ, (n : ℝ) ≤ (1 + ε) * d ∧ d ≤ radius w n) ∧
  (∀ d > 0, ∀ n : ℕ, d ≤ radius w n → d < n)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On MATCH:** The English says what Result says. "Every place is eventually reached" sounds like more than Result states, but it follows from part 1. Take d = D. You get an n with D ≤ R(n), and then every smaller d is also within R(n). "Warning less than ε·d" is just n − d ≤ εd. The English also says openly that R(n) is a sum of yearly speed samples, not the true wall radius. So the wording claims nothing extra. The weak point is the model, not the wording: a sum of yearly samples is not the physical radius.

**On FROM_WILD:** NO. The wild claim is that the electroweak vacuum is false, decays with Γ > 0, and has a lifetime of about 10^139 years. The proof never uses any of that. Result needs only two things:
- (a) `wallSpeed → 1`. This is a fact about bubble walls in any first-order vacuum decay (Coleman 1977; Coleman–De Luccia 1980). It is not specific to the Standard Model being metastable.
- (b) `wall_subluminal`. This is a World axiom, a modelling assumption.

From there it is pure maths. A sequence tending to 1 has a Cesàro mean tending to 1 (`Filter.Tendsto.cesaro`), and a little floor arithmetic finishes the job. The conclusion is the same for any function with values in [0,1) that tends to 1. The potential, Γ, τ and the lifetime band are never used. The "why the hypothesis is needed" counterexample (wallSpeed ≡ 0) only shows that the kinematic clause matters, not the metastability. Here the hypothesis is just dressing around a Cesàro lemma.

**On NOVELTY:** The physics is textbook. Coleman–De Luccia state that the bubble expands at a speed asymptotically approaching light. The well-known comment that "we would not see it coming" goes back to Coleman's 1977 "Fate of the false vacuum" and is widely repeated; I'm citing that from memory, since no search result quotes it. That warning time becomes a vanishing fraction of the light travel time, while staying positive by causality, follows immediately from v → c with v < c. My search for "vacuum decay bubble wall approaches speed of light no warning observers Coleman De Luccia" turned up:
- Coleman & De Luccia 1980: https://gwern.net/doc/science/physics/astronomy/1980-coleman.pdf
- Topics in vacuum decay (Ph.D. thesis): https://arxiv.org/pdf/1505.06397
- A Primer on Instanton Physics: https://arxiv.org/pdf/2610.38717
- Coleman tunneling lecture notes (LMU): https://www2.physik.uni-muenchen.de/lehre/vorlesungen/wise_21_22/Neutrino-Mass-and-Grand-Unification/Material/coleman_tunneling.pdf

**Verdict:** Not worth keeping. It's a correct but trivial piece of kinematics, it doesn't depend on the metastability claim, and the physics is already known.
