# A metastable-vacuum bubble gives a vanishing fraction of advance warning

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [052-a-metastable-vacuum-bubble-gives-a-vanishing-fraction-of-adv-try2.lean](052-a-metastable-vacuum-bubble-gives-a-vanishing-fraction-of-adv-try2.lean)

## Result

A true-vacuum bubble nucleates at time 0. Its wall moves with speed v(t), which we take to be continuous. By time T the wall has travelled R(T) = ∫₀ᵀ v(t) dt.

Consider an observer at distance R(T). The wall hits them at time T. The first light from the nucleation event reached them earlier, at time R(T). So their advance warning lasts W(T) = T − R(T).

The result holds in every world satisfying the hypothesis: the warning as a fraction of elapsed time, W(T)/T, tends to 0 as T → ∞. Causality keeps the warning at least zero at every distance. Even so, the warning shrinks to a negligible share of the light-travel time. Distant observers get essentially no notice before the bubble arrives, and no distance is large enough to guarantee a fixed fraction of lead time.

## How it follows from the hypothesis

1. The hypothesis says the wall speed tends to 1. Given ε > 0, choose T₀ ≥ 0 so that v(t) ≥ 1 − ε/2 for all t ≥ T₀.
2. Split the integral at T₀: R(T) = ∫₀^{T₀} v + ∫_{T₀}^T v. The first part is at least 0 because v ≥ 0. The second part is at least (T − T₀)(1 − ε/2), because v stays above the constant 1 − ε/2 on that interval. Together these give W(T) ≤ T₀ + (ε/2)T (lemma `wall_integral_bound`).
3. Subluminality (v < 1) gives R(T) ≤ T, so W(T) ≥ 0 (lemma `wall_integral_le`).
4. Take T ≥ max(T₀ + 1, 4T₀/ε + 1). Then T₀ < εT/4, so 0 ≤ W(T)/T < ε/4 + ε/2 < ε. This proves W(T)/T → 0.

## Why the hypothesis is needed

Causality alone only gives 0 ≤ W(T)/T ≤ 1. Consider a world whose bubble wall moves at a constant half the speed of light. It satisfies every axiom of `World`, and its wall speed is continuous and subluminal. In that world W(T)/T = 1/2 for every T > 0, so `Result` fails (`needs`). The warning fraction is forced to zero only by the wild claim that the wall approaches the speed of light.

```lean
/-- Advance warning as a fraction of elapsed time: an observer at the distance the wall
reaches at time `T` sees the nucleation flash at time `∫₀ᵀ v` and is hit at time `T`. -/
def warningFraction (w : World) (T : ℝ) : ℝ :=
  (T - ∫ t in (0:ℝ)..T, w.wallSpeed t) / T

/-- For a continuously moving wall, the fractional advance warning tends to zero. -/
def Result (w : World) : Prop :=
  Continuous w.wallSpeed →
    Filter.Tendsto (warningFraction w) Filter.atTop (nhds 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (fails):** The core claim is correct: if the wall speed is continuous, W(T)/T → 0. But the English says more than Result does.
  - "Distant observers get essentially no notice" is not proved. Result only says the warning shrinks as a *fraction* of travel time. The actual warning W(T) = T − R(T) can grow without limit. For example, if v(t) = 1 − 1/(1+t), then W(T) ≈ log T, which goes to infinity.
  - "Causality keeps the warning at least zero" is a side lemma, not part of Result.
  - The framing "holds in every world satisfying the hypothesis" hides the fact that the proof uses only one conjunct of the hypothesis.
- **FROM_WILD (fails):**
  - The proof uses only the conjunct `Tendsto wallSpeed atTop (nhds 1)`. Metastability (∃φ, V φ < V v), Γ > 0 and τ ≈ 10^139 yr are never used, so the wild content (that the vacuum decays, and its lifetime) plays no part.
  - The conjunct it does use is not the wild part. Walls that speed up toward c are standard Coleman–De Luccia bubble dynamics from 1980.
  - Mathematically, Result is just Cesàro averaging: if v(t) → 1, then (1/T)∫₀ᵀ v → 1. That is textbook analysis.
  - The `needs` counterexample (constant v = ½) only shows the limit assumption is needed. It does not show that anything wild is needed.
- **NOVELTY (known):** "A bubble expanding at nearly c gives essentially no warning" is folklore that goes back to Coleman–De Luccia (1980). Sengupta, Stojkovic and Dai (2025) treat it explicitly: walls at c give zero warning, and with friction a precursor can arrive about 3 years early from 1 Mly away. The fractional version here adds nothing physically. Search used: "vacuum decay bubble wall speed of light no warning observer Coleman De Luccia".
- **Verdict:** Not worth keeping. It is a decorative use of one non-wild conjunct, wrapped around a known averaging lemma.
- **Sources:**
  - [Coleman & De Luccia 1980](https://gwern.net/doc/science/physics/astronomy/1980-coleman.pdf)
  - [The Signals of Doomsday I (arXiv 2501.15848)](https://arxiv.org/html/2501.15848v4)
  - [LessWrong: Destroying the universe](https://www.lesswrong.com/posts/EvJ2fMzLQLvYooumu/destroying-the-universe-how-hard-can-it-be)
