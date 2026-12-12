# A metastable Higgs vacuum forces a non-convex potential and a bubble wall that never reaches a terminal speed

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try3.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try3.lean)

## Result
Take any world that satisfies the metastability hypothesis. Two things follow.

1. **The potential is not convex.** The Standard-Model effective potential `V` cannot be convex on the whole field line. This matters physically because the exact 1PI effective potential (a Legendre transform) is always convex. So a metastable vacuum only makes sense for the non-convex, RG-improved perturbative potential, not for the exact convex effective potential.
2. **The wall never stops speeding up.** The true-vacuum bubble wall has no terminal speed. Whatever speed it has at time `t`, there is a later time `s > t` when it moves strictly faster. Its speed is never maximised at any moment.

## How it follows from the hypothesis
1. The hypothesis gives a field value `φ` with `V φ < V v`, a lower-energy state. It also gives `wallSpeed → 1` as `t → ∞`.
2. Suppose, for contradiction, that `V` is convex. Look at the segment `g(t) = (1 - t) v + t φ`. This map is continuous and `g(0) = v`, so `g(t) → v` as `t → 0⁺`.
3. `v` is a local minimum, so for all small enough `t > 0` we get `V v ≤ V(g t)`. We can also pick such a `t` with `0 < t < 1`.
4. Convexity gives `V(g t) ≤ (1 - t) V v + t V φ`. Since `t > 0` and `V φ < V v`, this means `t V v ≤ t V φ < t V v`, which is a contradiction. So `V` is not convex.
5. For the wall, fix `t`. Causality gives `wallSpeed t < 1`. Because `wallSpeed → 1`, eventually `wallSpeed s > wallSpeed t`. Also, eventually `s > t`. Both hold at once for some `s`, and that `s` is the required later, faster time.

## Why the hypothesis is needed
The modelling assumptions alone (a local minimum at `v`, a subluminal wall) allow a world with a constant potential, which is convex, and a wall moving at a constant speed of 1/2. In that world the wall's speed is never exceeded later, so `Result` fails. The proof of non-convexity uses the lower-energy state. The proof that the wall never settles uses the limit `wallSpeed → 1` together with subluminality. Neither part follows from the bare tunnelling rate.

```lean
/-- The SM effective potential is not convex, and the bubble wall never attains a
terminal speed: at every moment it will later be strictly faster. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  ∀ t : ℝ, ∃ s : ℝ, t < s ∧ w.wallSpeed t < w.wallSpeed s
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The two formal statements line up with the English headline: V is not convex, and for every t there is a later s where the wall is strictly faster. The English goes further than Result in two places.
- It adds a physics reading: a metastable vacuum "only makes sense for the non-convex, RG-improved perturbative potential, not for the exact convex effective potential." Result says nothing like this. In fact the World structure lets V be any function, so the Lean statement says nothing about which potential is meant.
- "Never reaches a terminal speed" can mislead. The wall does approach a limiting speed, c = 1. What Result actually says is only that the speed function never attains its supremum and is never eventually non-increasing.

Under the "if unsure, answer NO" rule, these extras make it NO.

**From the wild part.** The wild content of the hypothesis is Γ > 0 (tunnelling actually happens) and τ ≈ 10^139 yr. Result uses neither. Both parts of Result follow from trivial or textbook facts.
- Part 1 is the standard fact that a local minimum of a convex function is a global minimum. Put that together with the assumed local minimum at v and the existence of some φ with V φ < V v. This is a one-line consequence of convexity, applied to a hand-picked assumption.
- Part 2 is plain real analysis. If f(t) < 1 for all t and f → 1, then f never reaches its supremum, so f(t) < f(s) for some s > t. This comes from the modelling field `wall_subluminal` together with the limit clause.
- The proof's own "why the hypothesis is needed" section admits that neither part depends on the tunnelling rate. The decay rate and lifetime, which are the real physics claim, play no role.
- The physical content is also empty. Any double-well or tilted potential is non-convex, and any wall approaching c from below "keeps accelerating". Neither statement is specific to the Higgs or the Standard Model.

**Novelty.**
- "Convex ⇒ every local minimum is global" is in every convex-analysis textbook.
- The tension between the exact effective potential, which is convex because it is a Legendre transform, and a perturbative potential that is non-convex or metastable is decades old (Fujimoto, O'Raifeartaigh and Parravicini 1983; Weinberg and Wu 1987). Recent papers still discuss it, e.g. Plascencia and Tamarit, [arXiv:1510.07613](https://arxiv.org/pdf/1510.07613), "Convexity, gauge-dependence and tunneling rates"; Alexandre, [arXiv:1603.01540](https://arxiv.org/pdf/1603.01540); the review [hep-ph/0702295](https://arxiv.org/pdf/hep-ph/0702295); and [hep-ph/9902264](https://arxiv.org/pdf/hep-ph/9902264).
- That a vacuum bubble wall asymptotes to the speed of light is standard Coleman–De Luccia physics.

Search: "effective potential convexity metastable vacuum perturbative non-convex Legendre transform".

**Verdict: don't keep it.** It is a trivial lemma dressed up as Higgs metastability physics.

Sources:
- [arXiv:1510.07613](https://arxiv.org/pdf/1510.07613)
- [arXiv:1603.01540](https://arxiv.org/pdf/1603.01540)
- [hep-ph/0702295](https://arxiv.org/pdf/hep-ph/0702295)
- [hep-ph/9902264](https://arxiv.org/pdf/hep-ph/9902264)
- [arXiv:1507.02498](https://arxiv.org/pdf/1507.02498)
