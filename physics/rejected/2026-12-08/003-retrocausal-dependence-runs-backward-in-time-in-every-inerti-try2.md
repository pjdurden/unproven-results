# Retrocausal dependence runs backward in time in every inertial frame

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [003-retrocausal-dependence-runs-backward-in-time-in-every-inerti-try2.lean](003-retrocausal-dependence-runs-backward-in-time-in-every-inerti-try2.lean)

## Result

Take a hidden-state model of a two-wing quantum experiment in which the hidden state's law depends on a future measurement setting. Then **every** inertial observer (any boost velocity v with |v| < 1) sees the following: the hidden state's law depends on a setting that is chosen at a measurement event which, in that observer's own time coordinate t' = γ(t − v·x), comes strictly later than the event where the hidden state sits. No change of frame turns the dependence into ordinary forward-in-time influence. The direction of the dependence, from a later choice to an earlier state, is a Lorentz-invariant fact.

The converse also holds. It is proved below as `reverse`, by taking the rest frame v = 0. So, given the light-cone structure, Result is equivalent to the hypothesis. Here "the law depends on a setting" means the same thing as in the hypothesis: the two hidden-state kernels are not equal for almost every past.

## How it follows from the hypothesis

1. The hypothesis gives one of two cases. Either changing the setting at A (with B's setting fixed) changes the hidden law on a non-null set of pasts (`DependsOnA`), or the same happens for B (`DependsOnB`).
2. Fix any subluminal velocity v = (v₁, v₂, v₃) with V = v₁² + v₂² + v₃² < 1. The boosted time of an event p is (p.t − v·p⃗)/√(1 − V).
3. The light-cone axiom `hidden_before_A` (or `_B`) gives Δt > 0 and |Δx⃗|² ≤ Δt² between the hidden event and that measurement event.
4. Cauchy–Schwarz in three dimensions (Lagrange's identity: the gap is a sum of three squares) gives (v·Δx⃗)² ≤ V·|Δx⃗|².
5. Chain this with step 3: (v·Δx⃗)² ≤ V·|Δx⃗|² ≤ V·Δt² < Δt². The last inequality holds because V < 1 and Δt² > 0.
6. Since Δt > 0, step 5 gives v·Δx⃗ < Δt. So the numerator of the boosted time difference is positive.
7. The factor 1/√(1 − V) is positive, so the boosted time of the measurement event is strictly larger than that of the hidden event (`boost_lt`).
8. Combine step 1 with step 7 for the same wing, for every v. That is `main`. For the converse (`reverse`), use v = 0 to recover the dependence.

## Why the hypothesis is needed

Look at the world `mkW` with a constant hidden kernel (the `notAlways` world). There, no change of either setting changes the hidden law. In the rest frame, neither wing has a setting on which the hidden law depends, so Result fails. Formally, `reverse` turns Result back into the hypothesis, which `notAlways` rules out for this world. The light-cone geometry alone only says the measurements come later in every frame. It is the retrocausal dependence that makes a later choice matter to the earlier state.

```lean
open MeasureTheory ProbabilityTheory

/-- A velocity strictly slower than light (c = 1). -/
def Subluminal (v : ℝ × ℝ × ℝ) : Prop :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 < 1

/-- Time coordinate of event `p` for an inertial observer moving with velocity `v`
(Lorentz boost: t' = γ (t - v·x)). -/
def boostTime (v : ℝ × ℝ × ℝ) (p : Event) : ℝ :=
  (p.t - (v.1 * p.x + v.2.1 * p.y + v.2.2 * p.z)) /
    Real.sqrt (1 - (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2))

/-- The hidden law depends on the setting fixed at measurement event A. -/
def DependsOnA (w : World) : Prop :=
  ∃ (a a' : Fin w.sA) (b : Fin w.sB),
    ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o

/-- The hidden law depends on the setting fixed at measurement event B. -/
def DependsOnB (w : World) : Prop :=
  ∃ (a : Fin w.sA) (b b' : Fin w.sB),
    ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o

/-- In every inertial frame, the hidden state's law depends on a setting chosen at an
event that frame places strictly later than the hidden state. -/
def Result (w : World) : Prop :=
  ∀ v : ℝ × ℝ × ℝ, Subluminal v →
    (DependsOnA w ∧ boostTime v w.hiddenAt < boostTime v w.measA) ∨
    (DependsOnB w ∧ boostTime v w.hiddenAt < boostTime v w.measB)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. Result says that for every subluminal v, either DependsOnA holds and A comes later in that frame, or DependsOnB holds and B comes later. That is what the English claims. One phrase goes a bit further than Lean: "No change of frame turns the dependence into ordinary forward-in-time influence." It could be read as being about causation, but Lean only states time ordering in each frame together with dependence of the hidden-state law on a setting. I count it as a match because the formal content is stated accurately.
- **From the wild part: no.**
  - The hypothesis is only passed through. Result is Hypothesis plus one standard geometric fact: if p is in the causal past of q (Δt > 0 and |Δx|² ≤ Δt²), every subluminal boost keeps p strictly earlier than q. That fact is textbook special relativity: the time order of timelike or null-separated events doesn't depend on the frame. It follows from Cauchy–Schwarz.
  - The "backwards in time" part comes from the modelling axioms `hidden_before_A` and `hidden_before_B`, which place the hidden state in the causal past of both measurements. It doesn't come from the retrocausal hypothesis.
  - The English admits the two are equivalent (`reverse`, using v = 0), so Result is the hypothesis restated with a frame-invariance fact attached.
  - The retrocausal content (DependsOnA/B) is carried through without being used in any argument. Nothing about Bell correlations, Born agreement, `agrees`, LocallyCausal or FreeSettings plays any role.
- **Novelty: known.** The frame-independence of causal order inside the light cone is standard special relativity. In the retrocausality literature, the point that influences confined to light cones give a Lorentz-invariant account is the original motivation for these models (Costa de Beauregard, Price, Wharton), not a new result.
- **Search.** I ran one web search: "retrocausality Lorentz invariant hidden state depends on future measurement settings past light cone Price Wharton". It turned up Price 2010/11, Price–Wharton 2013, Wharton's 2015 model paper, a 2019 paper on Lorentz-invariant retrocausal hidden variables, and the Stanford Encyclopedia entry. All of them treat Lorentz invariance as the motivation for retrocausal models.
- **Verdict.** Not worth keeping. It is a restatement of the hypothesis joined to a textbook fact about relativity.

Sources:
- [arXiv:1002.0906 (Price)](https://www.arxiv.org/pdf/1002.0906v3)
- [arXiv:1307.7744 (Price & Wharton)](https://arxiv.org/pdf/1307.7744)
- [arXiv:1506.08925](https://arxiv.org/pdf/1506.08925)
- [arXiv:1904.08134](https://arxiv.org/pdf/1904.08134)
- [SEP: Retrocausality in Quantum Mechanics](https://plato.stanford.edu/archives/sum2023/entries/qm-retrocausality/)
