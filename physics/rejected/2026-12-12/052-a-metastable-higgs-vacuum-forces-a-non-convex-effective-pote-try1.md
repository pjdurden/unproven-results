# A metastable Higgs vacuum forces a non-convex effective potential

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean)

## Result
In any world where the Andreassen–Frost–Schwartz metastability claim holds, the Standard Model effective Higgs potential `V` is **not convex** on the real line.

This matters physically. The exact one-particle-irreducible effective potential is a Legendre transform, so it is always convex. The result shows that the metastability picture can only be stated with a potential that is not that exact object. Here that potential is the RG-improved perturbative potential, extrapolated with no new physics. The proof needs only two facts: our vacuum is a local minimum, and a lower state exists. From those, any convex potential is ruled out, whatever its shape.

## How it follows from the hypothesis
1. The hypothesis gives a field value `φ` with `V φ < V v`. The `World` structure gives that `v` is a local minimum. So there is an `ε > 0` such that `V v ≤ V y` whenever `|y - v| < ε`.
2. Suppose `V` were convex. Set `t = ε / (2(|φ - v| + ε))`. Then `0 < t < 1` and `t·|φ - v| < ε`.
3. Take the point `y = (1 - t)·v + t·φ`. Since `|y - v| = t·|φ - v| < ε`, the local-minimum property gives `V v ≤ V y`.
4. Convexity gives `V y ≤ (1 - t)·V v + t·V φ = V v - t·(V v - V φ)`. This is strictly less than `V v`, because `t > 0` and `V φ < V v`.
5. Steps 3 and 4 contradict each other, so `V` is not convex.

## Why the hypothesis is needed
The `World` structure allows a perfectly flat potential `V ≡ 0` with `Γ = 0`. That potential is convex, has `v = 1` as a local minimum, and satisfies every field of the structure. So the non-convexity comes entirely from the claim that a lower-energy state exists. That is the "false vacuum" part of the hypothesis; the structure's axioms alone do not give it.

```lean
/-- The effective Higgs potential is not a convex function of the field. -/
def Result (w : World) : Prop := ¬ ConvexOn ℝ Set.univ w.V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** `Result` says only that `V` is not convex on ℝ, and the English headline and proof sketch say the same. The commentary goes further than the theorem: the remarks about the exact 1PI potential being a convex Legendre transform, and the claim that metastability "can only be stated with" a non-exact potential, are not formalised. They are interpretation, not extra content in `Result`, so I'm accepting the match, but only just.
- **From the wild part.** The proof uses one conjunct of the hypothesis: some `φ` has `V φ < V v`. It also uses the structure's modelling axiom that `v` is a local minimum. Everything else in the hypothesis plays no role: `Γ > 0`, the wall speed going to `c`, and the 10^139-year lifetime. What remains is a textbook fact: for a convex function, any local minimum is a global minimum. "Local min plus a strictly lower point implies not convex" is just the contrapositive of that, and it holds for any function, whatever it means physically. The "wild" content (tunnelling, bubble dynamics, the lifetime figure) is not needed. The hypothesis supplies only the trivial existence of a lower point, which is the definition of "false vacuum," not a consequence of it. Per the instructions, that is NO.
- **Novelty.** The physics point is long established. A metastable or false vacuum can only be described by a non-convex perturbative or RG-improved potential, while the exact effective potential is convex (it roughly resembles the convex hull of the classical one). This goes back to Weinberg & Wu (1987), who showed the non-convex perturbative V is still physically meaningful and that its imaginary part gives the decay rate. Einhorn & Jones review it (hep-ph/0702295), and it is debated specifically for the SM Higgs instability (Branchina et al., arXiv:0802.4423). The mathematical core is standard convex analysis.
- **Verdict.** Don't keep it. It is a trivial and well-known consequence of the definition of a false vacuum.

Sources:
- [Einhorn & Jones, The Effective Potential, the RG and Vacuum Stability (hep-ph/0702295)](https://arxiv.org/pdf/hep-ph/0702295)
- [Branchina et al., Effective potential and vacuum stability (0802.4423)](https://arxiv.org/pdf/0802.4423)
- [Convexity and tunnelling rates (1510.07613)](https://arxiv.org/pdf/1510.07613.pdf)
- [arXiv:1603.01540](https://arxiv.org/pdf/1603.01540v1)
- [Frampton 1977, Consequences of vacuum instability in QFT](https://ui.adsabs.harvard.edu/abs/1977PhRvD..15.2922F/abstract)
