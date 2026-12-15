# Fleeing prolongs life against one vacuum bubble but shortens life expectancy in a decaying vacuum

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [052-fleeing-prolongs-life-against-one-vacuum-bubble-but-shortens-try2.lean](052-fleeing-prolongs-life-against-one-vacuum-bubble-but-shortens-try2.lean)

## Result

Setting: flat static space, with nucleation starting everywhere at time 0. Bubbles nucleate as a Poisson process at rate Γ per unit four-volume, start at negligible size, and grow with the wall speed of the given world. A traveller may follow any route that never exceeds light speed, and dies on first touching a bubble. "Own time" is time on the traveller's clock.

1. **One bubble: running helps.** A bubble nucleates at distance d, and you run directly away at constant speed u < 1.
   - For any k below the Doppler factor √((1+u)/(1−u)), you are still ahead of the wall at own time k·d.
   - For any k above that factor, the wall has passed you by own time k·d, once d is large.
   - Staying put (u = 0) gives the factor 1. Flight therefore multiplies your remaining own time by √((1+u)/(1−u)), which has no upper limit as u approaches 1, yet you are always caught.

2. **The whole decaying vacuum: running hurts.** The mean own time lived by someone who stays at rest is finite.
   - For every route whose speed is at least u almost all the time, the mean own time lived is at most √(1−u²) times the stay-at-home value. The route may turn, zigzag or return.
   - If u > 0, it is strictly smaller than the stay-at-home value.
   - Taking u = 0 shows that no route at all beats staying at rest.

The tactic that works against each distant bubble is therefore counterproductive against all of them together. "At rest" means at rest in the frame where nucleation starts simultaneously.

## How it follows from the hypothesis

1. **Bubble radius.** The radius is the integral of the wall speed. Walls are subluminal, so radius(t) ≤ t. Walls approach light speed, so for each c < 1 there is an N with radius(t) ≥ c(t − N) for t ≥ N.
2. **Chase.** The runner's own time p corresponds to time T = p/√(1−u²). The bound radius(T) ≤ T keeps the runner ahead while T(1−u) < d. The lower bound, with c close enough to 1, shows the wall has overtaken once T(1−u) exceeds d by a fixed factor and d is large. In own time the threshold is d√(1−u²)/(1−u) = d√((1+u)/(1−u)).
3. **Lethal region.** For a route γ, let the lethal set at time T be all nucleation events whose bubble has touched the traveller by T. Survival is exp(−Γ · four-volume). Subluminal motion makes this volume finite.
4. **No route has a smaller lethal region.** Translate the stay-at-home lethal set in space by γ(T). The translated set lies inside the lethal set of γ, because a bubble that reaches the origin by T becomes one that reaches γ(T) by T. Translation preserves four-volume, so at each time T the traveller's survival probability is at most that of someone at rest.
5. **Clocks.** Mean own time lived is the integral of survival times √(1−speed²). By step 4 and speed ≥ u, the integrand is at most √(1−u²) times the stay-at-home integrand.
6. **Finiteness.** By step 1 the radius eventually exceeds 1. The stay-at-home lethal volume then grows at least linearly in T. Since Γ > 0, survival is bounded by a decaying exponential and its integral is finite.
7. **Strictness.** The stay-at-home mean is also positive. Multiplying a positive finite number by √(1−u²) < 1 strictly lowers it.

## Why the hypothesis is needed

- **Decay (Γ > 0).** If the vacuum does not decay, the stay-at-home life expectancy is infinite and the result fails. This is the world used in `needs`. In particular, a vacuum that is the true minimum has Γ = 0 and falls in this case.
- **Walls approaching light speed.** This makes every runner with u < 1 get caught, and it fixes the Doppler factor as the exact threshold. If walls levelled off at a lower speed, a fast enough runner would escape forever.
- **What is not used.** The numerical value 10^139 years does not enter. The result holds for any lifetime the hypothesis allows.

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

/-- Nucleation events (after time `0`) whose bubble has touched a traveller on the
route `γ` at some moment up to time `T`. -/
def lethal (w : World) (γ : ℝ → Space) (T : ℝ) : Set (ℝ × Space) :=
  {q | 0 < q.1 ∧ ∃ t : ℝ, q.1 ≤ t ∧ t ≤ T ∧ dist q.2 (γ t) ≤ radius w (t - q.1)}

/-- Poisson probability that the traveller on route `γ` is still untouched at time `T`. -/
def survival (w : World) (γ : ℝ → Space) (T : ℝ) : ℝ :=
  Real.exp (-(w.Γ * (evMeasure (lethal w γ T)).toReal))

/-- Mean time lived, as measured on the traveller's own clock: the integral of the
survival probability against the proper time `sqrt (1 - speed ^ 2) dt`. -/
def ownLife (w : World) (γ : ℝ → Space) : ENNReal :=
  ∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (survival w γ t * Real.sqrt (1 - ‖deriv γ t‖ ^ 2))

/-- The route of somebody who stays at rest. -/
def home : ℝ → Space := fun _ => 0

/-- (1) Life expectancy at rest is finite. (2) Any route with speed at least `u` has mean
own lifetime at most `sqrt (1 - u ^ 2)` times that at rest, and strictly less if `0 < u`.
(3) Against a single bubble nucleated at distance `d`, running straight away at speed `u`
postpones the end, on the runner's clock, from about `d` to about
`sqrt ((1 + u) / (1 - u)) * d`, and no further. -/
def Result (w : World) : Prop :=
  ownLife w home ≠ ⊤ ∧
  (∀ γ : ℝ → Space, (∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t|) →
    ∀ u : ℝ, 0 ≤ u →
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))), u ≤ ‖deriv γ t‖) →
      ownLife w γ ≤ ENNReal.ofReal (Real.sqrt (1 - u ^ 2)) * ownLife w home ∧
      (0 < u → ownLife w γ < ownLife w home)) ∧
  (∀ u k : ℝ, 0 ≤ u → u < 1 →
    (k < Real.sqrt ((1 + u) / (1 - u)) →
      ∀ d p : ℝ, 0 < d → 0 ≤ p → p ≤ k * d →
        radius w (p / Real.sqrt (1 - u ^ 2)) < d + u * (p / Real.sqrt (1 - u ^ 2))) ∧
    (Real.sqrt ((1 + u) / (1 - u)) < k →
      ∀ᶠ d : ℝ in Filter.atTop,
        d + u * (k * d / Real.sqrt (1 - u ^ 2)) <
          radius w (k * d / Real.sqrt (1 - u ^ 2))))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The bullets track the three conjuncts of `Result`, and the main modelling choices are disclosed: flat static space, nucleation from time 0, Poisson survival, negligible initial bubble size, and the preferred rest frame.
- "Flight multiplies your remaining own time by √((1+u)/(1−u))" is only a leading-order statement for large d. `Result` gives a lower bound at every d, but the upper bound only for d sufficiently large, with a threshold that depends on u and k. The bullets say "once d is large", but the summary sentence drops it and should be qualified.
- "You are always caught" does follow. If the wall catches a runner who starts at a large d, it also catches one who starts closer.
- "Shortens life expectancy" means the traveller's own clock, and only relative to the frame where nucleation starts simultaneously. The text says so; the title does not.

**FROM_WILD.** This is a close call, and I answer NO under the "if unsure" rule. In favour of YES, the full `Result` does fail at Γ = 0, and the overtaking half of part 3 does need walls that approach c. Those uses are thin, for these reasons:
1. **The core of part 2 does not need decay.** "Own lifetime ≤ √(1−u²) × the stay-at-home value" follows from translating the lethal set plus time dilation. It holds for every Γ ≥ 0, trivially at Γ = 0, where the resting lifetime is infinite.
2. **Γ > 0 only supplies finiteness.** A constant positive hazard gives a finite mean lifetime, which is close to restating "the vacuum decays". Strictness is then just "positive finite number × factor < 1".
3. **In the limit the hypothesis points to, the bubbles drop out.** With walls at exactly c, the lethal set at time T is the past light cone of the traveller's position, cut off at time 0. Its four-volume is πT⁴/3 for every route, so survival at coordinate time T does not depend on the route. The whole effect is then that a moving clock ticks less before a deadline set in coordinate time. Any route-independent hazard with a finite mean gives the same conclusion.
4. **Part 3 is relativistic pursuit kinematics.** It uses only subluminal walls (a modelling assumption of `World`) and wall speed → 1. It never uses Γ > 0, the lower vacuum state or the lifetime. Any front that accelerates towards c gives the same Doppler factor.
5. **The distinctive Standard Model content is unused.** The lower-energy state and the 10^139-year lifetime play no role, and the write-up admits the latter.

**NOVELTY.** I found no source stating the combined result: the Doppler gain against one bubble, versus rest being optimal against a Poisson population of bubbles. This was a limited search. I read only the abstract pages of two papers and relied on search summaries for the rest. The ingredients are standard, so "not found" should not be read as "deep".

Searches covered:
- outrunning a vacuum-decay bubble, proper time and time dilation
- survival probability along a worldline and past light-cone four-volume
- escaping vacuum decay by spaceship, with the Doppler factor
- maximising observer lifetime under vacuum decay
- a Physics Stack Exchange-style query on outrunning a bubble
- Poisson nucleation, an observer at rest and the twin paradox

Nearest related work:
- https://arxiv.org/abs/hep-th/0612242 (Eternal inflation, bubble collisions, and the persistence of memory): the closest antecedent. The abstract covers observer-dependent, anisotropic collision rates. A search summary also reports that nucleation rates per unit proper time differ between observers. I did not check the full text for a lifetime comparison.
- https://arxiv.org/abs/2012.00631 (Bubble nucleation as seen by different observers): relatively moving detectors. The abstract mentions no survival or lifetime result.
- https://arxiv.org/pdf/1208.1335 (Observer dependence of bubble nucleation and Schwinger pair production): same topic, seen only in search results.
- https://arxiv.org/pdf/1003.5909 (Metastability in Anti de Sitter Space): per the search summaries, survival probability and finite proper lifetime for observers in a false vacuum, with no comparison of routes.
- https://arxiv.org/html/2501.15848v5 (The Signals of Doomsday I): per the search summary, near-light-speed Higgs-decay walls and limits on advance warning, not fleeing.

**Verdict.** Not worth keeping as a consequence of the wild hypothesis. It is a neat and apparently unpublished puzzle, but its content is time dilation plus relativistic pursuit, with vacuum decay mainly supplying the deadline.
