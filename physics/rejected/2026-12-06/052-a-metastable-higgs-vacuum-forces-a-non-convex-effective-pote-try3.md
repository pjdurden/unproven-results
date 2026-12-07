# A metastable Higgs vacuum forces a non-convex effective potential

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try3.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try3.lean)

## Result
In any world where the hypothesis holds, the Standard-Model effective Higgs potential V is not a convex function of the field.

This matters physically. The exact quantum effective potential, defined as a Legendre transform, is always convex. So if the electroweak vacuum really decays, the RG-improved potential used in the metastability analysis cannot be that exact convex object. It has to be a non-convex, perturbatively defined landscape with a barrier region between our vacuum and the deeper state. No convex model of the Higgs sector, such as a single-well potential, can describe a metastable vacuum.

## How it follows from the hypothesis
1. The hypothesis gives a field value φ with V(φ) < V(v): there is a lower-energy state.
2. The world's modelling assumption says v is a local minimum. So there is a neighbourhood of v where V ≥ V(v).
3. Suppose, for contradiction, that V is convex on ℝ. Consider the points x_t = v + t(φ − v). As t → 0⁺ these points tend to v, so for all small t > 0 (with t < 1) we have V(v) ≤ V(x_t).
4. Since x_t = (1 − t)v + tφ, convexity gives V(x_t) ≤ (1 − t)V(v) + tV(φ).
5. Because t > 0 and V(φ) < V(v), we get tV(φ) < tV(v). That makes (1 − t)V(v) + tV(φ) < V(v), which contradicts step 3. So V is not convex.

## Why the hypothesis is needed
The structure's other assumptions are fully compatible with a convex potential. Take V(φ) = (φ − 1)², with v = 1 as its (global) minimum, Γ = 0, and any subluminal wall-speed profile. This world satisfies every field of `World`, and V is convex, so `Result` fails there. The only thing that rules out convexity is the hypothesis's claim that our vacuum is false: a lower state exists, which is also what Γ > 0 requires through `stable_noDecay`.

```lean
/-- The Higgs effective potential is not a convex function of the field value. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The one-sentence "Result" matches `¬ ConvexOn ℝ Set.univ w.V`. The English then claims more than the Lean says. It says the RG-improved potential "cannot be that exact convex object", that it "has to be a non-convex … landscape with a barrier region", and that "no convex model of the Higgs sector … can describe a metastable vacuum". None of that is formalized. `Result` says nothing about Legendre transforms, the exact effective potential, barriers, or models outside `World`. The physics framing is also off. Real metastability analyses already know the perturbative potential is non-convex and the exact one is convex. That gap is a known feature of how the potential is defined, not something that "metastability forces".
- **FROM_WILD:** The proof only uses (a) the modelling field `v_localMin` and (b) the first conjunct of the hypothesis: some φ has V φ < V v. "A function with a local minimum that is not a global minimum is not convex" is a textbook fact: a convex function's local minima are global. Γ > 0, the wall speed tending to 1, and τ ≈ 10^139 (the actual physics and the wild numbers) are never used. The one ingredient used just restates "there is a lower state" and is a special case of standard convex analysis. It does not rest on the wild part. `sat` also shows that a toy quartic satisfies everything, so the hypothesis puts no real constraint on V.
- **NOVELTY:** The exact effective potential is always convex, while the perturbative or RG-improved potential used for tunnelling is non-convex. This is long known. Einhorn & Jones (hep-ph/0702295) says the exact potential is "always real and convex", roughly the convex hull of the classical one, and treats metastable states via tunnelling. Plascencia & Tamarit, "Convexity, gauge-dependence and tunneling rates" (1510.07613), discusses exactly this tension for vacuum-decay calculations. The underlying maths (a convex function's local minimum is global) is elementary.
- **Verdict:** Not worth keeping. The result is a trivial lemma dressed up in physics language, and the English overstates it.

Sources:
- [Einhorn & Jones, The Effective Potential, the Renormalisation Group and Vacuum Stability (hep-ph/0702295)](https://arxiv.org/pdf/hep-ph/0702295)
- [Plascencia & Tamarit, Convexity, gauge-dependence and tunneling rates (1510.07613)](https://arxiv.org/pdf/1510.07613)
- [Alexandre et al., arXiv:1603.01540](https://arxiv.org/pdf/1603.01540)
- [arXiv:1205.1160](https://www.arxiv.org/pdf/1205.1160)
- [arXiv:1507.02498](https://arxiv.org/pdf/1507.02498)
- [hep-ph/9902264](https://arxiv.org/pdf/hep-ph/9902264)
