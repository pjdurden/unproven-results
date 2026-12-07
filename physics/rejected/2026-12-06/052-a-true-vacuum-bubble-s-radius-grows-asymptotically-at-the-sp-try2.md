# A true-vacuum bubble's radius grows asymptotically at the speed of light: R(t)/t → 1

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [052-a-true-vacuum-bubble-s-radius-grows-asymptotically-at-the-sp-try2.lean](052-a-true-vacuum-bubble-s-radius-grows-asymptotically-at-the-sp-try2.lean)

## Result
Take any world where the wall speed is locally integrable. Define the radius of a nucleated true-vacuum bubble as R(t) = ∫₀ᵗ wallSpeed. Then R(t)/t → 1 as t → ∞.

In physical terms, the head start of a light signal sent from the nucleation point over the bubble wall is o(t). Measured as a fraction of the distance covered, the advance warning a distant observer gets goes to zero. The wall is subluminal at every moment, so the bubble never catches up with light. Even so, its averaged speed over its whole history becomes indistinguishable from c.

## How it follows from the hypothesis
1. **Upper bound.** Causality gives wallSpeed ≤ 1 everywhere. Integral monotonicity then gives R(t) ≤ t for t ≥ 0, so R(t)/t ≤ 1 < b for every b > 1 once t > 0 (`radius_le`).
2. **Lower bound.** Fix a < 1 and pick c with 0 < c, a < c < 1. The hypothesis says wallSpeed → 1, so there is a T ≥ 0 with wallSpeed(s) ≥ c for all s ≥ T.
3. Split ∫₀ᵗ into ∫₀ᵀ + ∫ᵀᵗ. The first piece is ≥ 0 because the wall speed is nonnegative. The second is ≥ c(t − T) by monotonicity against the constant c. So R(t) ≥ c(t − T) (`radius_ge`).
4. For t ≥ max(T, cT/(c − a) + 1) we get (c − a)t ≥ cT + (c − a) > cT. That gives R(t) ≥ ct − cT > at, so R(t)/t > a.
5. Steps 1 and 4 give the order characterisation of R(t)/t → 1 (`tendsto_order`).

## Why the hypothesis is needed
The world axioms only say the wall is subluminal and nonnegative. Take a world with constant wall speed 1/2. It satisfies every axiom and is integrable, but R(t)/t = 1/2 for all t > 0, so the limit is 1/2 and not 1 (`needs`). Only the wild claim that the wall accelerates to the speed of light rules out such worlds.

```lean
/-- Radius at time `t` of a true-vacuum bubble nucleated at time 0. -/
def bubbleRadius (w : World) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, w.wallSpeed s

def Result (w : World) : Prop :=
  (∀ a b : ℝ, IntervalIntegrable w.wallSpeed MeasureTheory.volume a b) →
    Filter.Tendsto (fun t => bubbleRadius w t / t) Filter.atTop (nhds 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says: assume the wall speed is locally integrable, define R(t) = ∫₀ᵗ wallSpeed, then R(t)/t → 1. That is exactly what `Result` states. The English also adds some physical gloss. "The light-signal head start is o(t)" is the same as t − R(t) = o(t), so it is just a restatement. "The bubble never catches up with light" follows from the axiom `wall_subluminal` and is not part of `Result`. Neither one goes beyond `Result`.
- **FROM_WILD: NO.**
  - The proof uses only one conjunct of the Hypothesis: `Tendsto wallSpeed atTop (nhds 1)`. It never uses the parts that make the claim wild: a lower vacuum exists (∃φ, V φ < V v), Γ > 0, and τ ≈ 10^139 yr. You could delete those parts and `Result` would still hold.
  - With that one conjunct, `Result` is a textbook fact. If f(s) → L and f is bounded and locally integrable, then (1/t)∫₀ᵗ f → L. This is a Cesàro / L'Hôpital-type averaging lemma about functions, not physics.
  - The `needs` counterexample (constant wall speed 1/2) only shows that the wall-speed conjunct is needed. It does not show that the metastability claim is needed.
  - The wall-speed conjunct is not the wild part anyway. It is standard Coleman bubble kinematics, and it holds for any bubble once it has nucleated, whatever the Higgs vacuum's fate. In fact the setup even allows Γ = 0 (no decay at all), and `Result` still holds as long as the wall-speed conjunct does.
  - So the hypothesis is used in a decorative, special-case way, and `Result` is a weaker restatement of one of its conjuncts.
- **NOVELTY: KNOWN.** Coleman's (1977) bubble expands along the hyperbola R(t) = √(R₀² + t²). That gives R/t → 1 and wall speed → c directly, and it is a much sharper result than this one. The fact is textbook material in the false-vacuum literature, including the [Andreassen–Frost–Schwartz](https://arxiv.org/abs/1707.08124) paper cited as the source. Search: "Coleman fate of the false vacuum bubble wall hyperbola approaches speed of light radius".
- **Verdict:** not worth keeping. It is an easy averaging lemma presented as a consequence of vacuum metastability.

Sources:
- [Coleman tunneling (LMU lecture PDF of Coleman 1977)](https://www2.physik.uni-muenchen.de/lehre/vorlesungen/wise_21_22/Neutrino-Mass-and-Grand-Unification/Material/coleman_tunneling.pdf)
- [arXiv 1704.06445 ,  R(t) = √(R̃₀² + t²)](https://arxiv.org/pdf/1704.06445)
- [arXiv 2209.00639 ,  uniformly accelerating Coleman bubbles](https://arxiv.org/pdf/2209.00639)
- [arXiv gr-qc/0508093](https://arxiv.org/pdf/gr-qc/0508093)
