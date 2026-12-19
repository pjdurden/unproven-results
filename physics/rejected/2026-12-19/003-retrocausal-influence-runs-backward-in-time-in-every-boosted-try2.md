# Retrocausal influence runs backward in time in every boosted frame, by at least the proper time

- Hypothesis: #3 Retrocausality ([file](../../hypotheses/003-retrocausality.md), [Lean](../../formal/H003.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [003-retrocausal-influence-runs-backward-in-time-in-every-boosted-try2.lean](003-retrocausal-influence-runs-backward-in-time-in-every-boosted-try2.lean)

## Result

Every world satisfying the hypothesis contains a measurement event e with two properties:

1. Changing the setting fixed at e changes the law of the hidden state on a non-null set of pasts. The other setting and the complete past are held fixed.
2. Take any inertial frame reached by a boost along x with speed |v| < 1, so that t' = (t − v x)/√(1 − v²). In that frame the hidden state's event comes strictly before e. The time gap t'(e) − t'(hidden) is also at least the proper time between the two events: its square is at least Δt² − Δx² − Δy² − Δz².

So for every boosted observer, the setting's influence on the hidden state points into the past. No such frame turns it into ordinary forward causation, or even makes the two events simultaneous. The backward gap never drops below a minimum that is the same in every frame.

## How it follows from the hypothesis

1. **Algebraic core (`alg`).** Assume T > 0, X² + Y² + Z² ≤ T² and v² < 1. Then T − vX > 0, because T ≤ vX would give T² ≤ (vX)² ≤ v²T² < T². Also (1 − v²)(T² − X² − Y² − Z²) ≤ (T − vX)². This holds because (T − vX)² − (1 − v²)(T² − X²) = (vT − X)² ≥ 0, and dropping Y² + Z² only helps since 1 − v² > 0.
2. **Boost geometry (`geom`).** Let h be strictly in the causal past of e. The boosted time difference is (Δt − vΔx)/√(1 − v²), and step 1 shows it is positive. Square it and use √(1 − v²)² = 1 − v²; step 1 then shows the square is at least the squared proper interval.
3. **Using the hypothesis (`main`).** The hypothesis gives a setting change in wing A or wing B that changes the law of the hidden state on a non-null set of pasts. That setting is fixed at measA or measB. The World fields `hidden_before_A` and `hidden_before_B` put the hidden state in the causal past of that event. Applying step 2 to this pair of events gives the backward ordering in every boosted frame and the proper-time bound.

## Why the hypothesis is needed

Result requires an actual setting whose change moves the law of the hidden state. Take the world `mkW` in which every hidden kernel is the constant kernel at δ₀. There, changing a setting never changes the hidden law, so no event e has property 1 and Result fails (`needs`). The Minkowski part on its own only describes where events sit. It becomes a claim about effects coming before their causes only when the retrocausal hypothesis supplies a cause located in the future of its effect.

```lean
open MeasureTheory ProbabilityTheory

/-- Time coordinate of an event in the frame boosted with speed `v` along `x`. -/
def boostT (v : ℝ) (p : Event) : ℝ := (p.t - v * p.x) / Real.sqrt (1 - v ^ 2)

/-- Squared Minkowski interval from `p` to `q` (positive for timelike separation). -/
def properSq (p q : Event) : ℝ :=
  (q.t - p.t) ^ 2 - (q.x - p.x) ^ 2 - (q.y - p.y) ^ 2 - (q.z - p.z) ^ 2

/-- The setting fixed at event `e` (one of the two measurement events) changes the
law of the hidden state, other setting and complete past held fixed, on a non-null
set of pasts. -/
def SettingAtMatters (w : World) (e : Event) : Prop :=
  (e = w.measA ∧ ∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o) ∨
  (e = w.measB ∧ ∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o)

/-- Some setting changes the hidden state, and in every boosted frame that hidden
state lies earlier than the setting event, by at least the proper time between them. -/
def Result (w : World) : Prop :=
  ∃ e : Event, SettingAtMatters w e ∧
    ∀ v : ℝ, |v| < 1 →
      boostT v w.hiddenAt < boostT v e ∧
        properSq w.hiddenAt e ≤ (boostT v e - boostT v w.hiddenAt) ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English matches Result with only small, harmless extras. One English property is that the setting at e changes the hidden law. That is `SettingAtMatters`. The other is that the hidden event comes earlier by a gap whose square is at least the squared interval. That is the boostT inequality plus properSq. Since the gap is positive, this is the same as "gap ≥ proper time." The English correctly says it covers only boosts along x. Phrases like "influence points into the past" and "no frame turns it into forward causation" are commentary on top of that, not new claims.

**From the wild part.** Retrocausality supplies only an existential witness: "some setting matters," which puts e at measA or measB. All the temporal content comes from two other places:
- **Modelling assumptions.** The World fields `hidden_before_A` and `hidden_before_B` place the hidden state strictly in the causal past of both measurements, by fiat.
- **Textbook special relativity.** The time order of timelike-separated events is the same in every inertial frame. The boosted time gap is at least the proper time, by the identity (T − vX)² − (1−v²)(T²−X²) = (vT−X)².

So "the influence runs backward in every frame" is just the definition (a future setting changes a past hidden state) combined with the World's geometry and the invariance of causal order. The hypothesis only selects which event e is. The `needs` theorem shows only that Result also contains the hypothesis's existential clause. It doesn't show that the hypothesis drives the physics. Result is basically a restatement of the hypothesis plus a standard Lorentz lemma.

**Novelty.** The invariance of timelike ordering is textbook. That retrocausal influence on λ is backward-directed and Lorentz-invariant is the stated starting point of Price's programme and of the Price–Wharton papers, not a new result. My search found no paper that writes down this exact boost inequality, but there's nothing in it to find.

**Verdict:** not worth keeping.

Sources:
- [Price, arXiv:1002.0906](https://www.arxiv.org/pdf/1002.0906v3)
- [Price & Wharton, arXiv:1307.7744](https://arxiv.org/pdf/1307.7744)
- [Price–Norsen dialogue, PMC7926661](https://pmc.ncbi.nlm.nih.gov/articles/PMC7926661)
- [arXiv:gr-qc/9406028](https://arxiv.org/pdf/gr-qc/9406028)
- [arXiv:1508.05533](https://arxiv.org/pdf/1508.05533)
