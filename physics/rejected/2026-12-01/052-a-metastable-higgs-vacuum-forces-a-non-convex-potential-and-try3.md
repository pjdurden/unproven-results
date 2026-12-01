# A metastable Higgs vacuum forces a non-convex potential and a bubble wall with no terminal speed

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try3.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-potential-and-try3.lean)

## Result
In any World satisfying the hypothesis, two things hold:

1. **The Higgs potential is not convex.** The function V is not convex on the whole real line.
2. **The bubble wall never stops accelerating for good.** Pick any moment t₀ after nucleation. At some later moment t > t₀ the wall is moving strictly faster than it was at t₀. So the wall never reaches a maximum or terminal speed.

The first part matters physically. Metastability can only be stated for a non-convex potential, such as the perturbative RG-improved potential the hypothesis uses. A convex potential cannot have a false vacuum. The second part is a kinematic fact about the bubble: it can never settle at a fixed subluminal speed.

## How it follows from the hypothesis
1. The hypothesis gives a field value φ with V(φ) < V(v). The World also says v is a local minimum of V.
2. Assume, for contradiction, that V is convex. Look at the path g(s) = (1 − s)v + sφ. It is continuous and g(0) = v, so it tends to v as s → 0. Because v is a local minimum, there is a δ > 0 with V(v) ≤ V(g(s)) whenever |s| < δ.
3. Take s = min(δ/2, 1/2), so 0 < s ≤ 1/2. Convexity gives V(g(s)) ≤ (1 − s)V(v) + sV(φ). Since s > 0 and V(φ) < V(v), the right side is strictly less than V(v). This contradicts step 2, so V is not convex.
4. Fix any time t₀. The World says the wall is subluminal, so wallSpeed(t₀) < 1. The interval (wallSpeed(t₀), ∞) is therefore a neighbourhood of 1.
5. The hypothesis says wallSpeed(t) → 1 as t → ∞. So for all large enough t, wallSpeed(t) > wallSpeed(t₀). Also, t > t₀ for all large enough t. Both conditions hold together eventually, so some time t satisfies both.

## Why the hypothesis is needed
Without the hypothesis, both parts of the Result can fail. Take this World:

- V is identically 0, and v = 1. This is a local minimum and also the global one.
- Γ = 0.
- The wall speed is identically 0. This is non-negative and subluminal.

Every field of World is satisfied. But the wall's speed at t₀ = 0 is never beaten later, so the Result fails (V is also convex here). Each part relies on a different piece of the hypothesis:

- **Non-convexity** comes from the lower-energy state. A local minimum of a convex function is always a global minimum, so no false vacuum can exist.
- **No terminal speed** comes from the claim that the wall goes to the speed of light, combined with causality. A wall that is always below c but tends to c cannot reach its supremum speed at any moment.

```lean
/-- The claim: the potential is not convex, and the bubble wall has no terminal speed:
its speed at any moment is strictly exceeded at some later moment. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  ∀ t₀ : ℝ, ∃ t : ℝ, t₀ < t ∧ w.wallSpeed t₀ < w.wallSpeed t
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (fails for the second part).** Result part 2 says only this: for every t₀ there is a later t with wallSpeed t > wallSpeed t₀. In other words, the wall never reaches its highest speed. The English goes further in two ways. Its title says "no terminal speed", but the hypothesis itself says the wall speed tends to 1. In physics that means the terminal speed is c, so the title contradicts the hypothesis. The English also says the wall "never stops accelerating for good". That is a monotonicity claim, and Result doesn't say it: the speed can drop often, as long as a higher value shows up later. On top of that, the sentence "Metastability can only be stated for a non-convex potential" is physics commentary that isn't formalized. The non-convexity part does match. The headline is misleading, so I'm answering NO.
- **FROM_WILD (fails).** Both parts are textbook facts that use the hypothesis only trivially.
  - Part 1: a local minimum of a convex function is a global minimum. So "v is a local minimum" (a modelling assumption in World) plus "∃φ, V φ < V v" gives non-convexity right away. The physics is not used. Γ > 0, the 10^139-year lifetime, the τ⁴ relation and the wall limit are never touched. The "lower-energy state" conjunct just restates "not a global minimum".
  - Part 2: if f(t) < 1 for all t and f(t) → 1, then f never attains its supremum. That is a one-line real-analysis fact. It combines the subluminality modelling assumption with the limit conjunct of the hypothesis. Nothing in the result depends on vacuum metastability, Standard Model running or the lifetime estimate. The wild content (that the universe will actually decay, and on what timescale) plays no role.
- **NOVELTY (known).** "Convex ⇒ every local minimum is global" is standard convex analysis. That a false vacuum requires a non-convex potential, and the tension with the convex Legendre-transform effective potential, has been discussed for decades: see Plascencia & Tamarit, "Convexity, gauge-dependence and tunneling rates", and Einhorn's review on the effective potential and vacuum stability. The wall-speed part is a trivial analysis exercise and has no physics content.
- **Verdict:** not worth keeping. It's a trivial corollary of the modelling assumptions plus a restated conjunct, and the English headline overclaims.
- Search: "false vacuum effective potential convexity metastable non-convex local minimum" (standard).

Sources:
- [Plascencia & Tamarit, Convexity, gauge-dependence and tunneling rates (arXiv:1510.07613)](https://arxiv.org/abs/1510.07613v3)
- [ar5iv version](https://ar5iv.arxiv.org/html/1510.07613)
- [The Effective Potential, the Renormalisation Group and Vacuum Stability (hep-ph/0702295)](https://arxiv.org/pdf/hep-ph/0702295)
- [JHEP10(2016)099](https://link.springer.com/10.1007/JHEP10(2016)099)
- [Plascencia/Tamarit talk slides (Sussex)](https://indico.cern.ch/event/507870/contributions/1187014/attachments/1246214/1835495/sussex.pdf)
- [Exact Schwinger Proper Time Renormalisation (arXiv:2311.12102)](https://arxiv.org/pdf/2311.12102)
