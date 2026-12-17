# A metastable Higgs potential cannot be convex between our vacuum and the deeper state

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [052-a-metastable-higgs-potential-cannot-be-convex-between-our-va-try3.lean](052-a-metastable-higgs-potential-cannot-be-convex-between-our-va-try3.lean)

## Result
Take a world where the electroweak vacuum is metastable as the hypothesis claims: our vacuum v is a local minimum of V, and some field value φ has V(φ) < V(v). Then V is **not convex** on the field interval between v and φ. Some non-convex region has to lie between our vacuum and the deeper state, and that region is where the tunnelling barrier sits.

This matters for physics because the exact quantum effective potential is convex: it is a Legendre transform, and a convex function's local minimum is always global. So if the vacuum really is false, the object that describes the decay cannot be the exact convex effective potential. It has to be a non-convex potential, such as the RG-improved perturbative one used in the metastability analysis. Without the metastability claim no such conclusion follows: a world with a convex (even constant) potential and no decay satisfies all the modelling assumptions.

## How it follows from the hypothesis
1. From the hypothesis, take φ with V(φ) < V(v). Assume, for contradiction, that V is convex on the interval between v and φ.
2. Because v is a local minimum, V(v) ≤ V(x) for all x near v. The path t ↦ v + t(φ − v) is continuous and starts at v when t = 0. So for every small enough t > 0, the point is close to v and V(v) ≤ V(v + t(φ − v)).
3. Pick one such t that also satisfies 0 < t < 1. This is possible because the right-neighbourhood filter of 0 is nontrivial.
4. Convexity, applied with weights (1 − t, t) to the endpoints v and φ, gives V(v + t(φ − v)) ≤ (1 − t)V(v) + tV(φ).
5. Since t > 0 and V(φ) < V(v), we have tV(φ) < tV(v). The right side of step 4 is therefore strictly less than V(v), which contradicts step 2.

## Why the hypothesis is needed
Take the world with V ≡ 0, v = 1, Γ = 0, and wall speed 1 − 1/(1 + t²). It meets every structural assumption: v is a local minimum, the stable vacuum gives Γ = 0, and the wall is subluminal. Its potential is convex on every interval, so the Result fails. The only thing that rules out convexity is the metastability claim (a state lower than our local minimum).

```lean
/-- The effective potential fails to be convex on the field segment between our vacuum
and some other field value: a non-convex (barrier) region separates them. -/
def Result (w : World) : Prop :=
  ∃ φ : ℝ, ¬ ConvexOn ℝ (Set.uIcc w.v φ) w.V
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean `Result` is a weak existential: for some φ, V is not convex on `uIcc v φ`. The English says more than that in three places. (a) Its headline names the deeper state: non-convex "between our vacuum and the deeper state". The proof does use that φ, but the formal statement only promises some φ. (b) It says the non-convex region "is where the tunnelling barrier sits". The Lean has no barrier, no maximum, and does not locate anything. (c) It adds physics claims: the exact effective potential is convex, so the object describing the decay "has to be" the RG-improved perturbative potential. None of that is in `Result` or the `World` structure, which only declares V as a function ℝ → ℝ.
- **FROM_WILD:** The proof uses one piece of the hypothesis: the first conjunct, that some φ has V(φ) < V(v). Combined with the modelling assumption `v_localMin`, the Result follows from a textbook fact: on a convex set, a local minimum of a convex function is a global minimum. The proof in the write-up is just that fact unpacked. Nothing in the result uses the wild parts of the hypothesis: Γ > 0, the bubble wall approaching light speed, or τ ≈ 10^139 yr. Any 1D function with a local minimum that is not global satisfies the Result. That covers the toy quartic used in `sat`, a double well, or anything else. So "the vacuum is false and will decay" is used only to supply "the minimum isn't global". The counterexample showing the hypothesis is needed (V ≡ 0) only shows that the existence of a deeper point is needed, which is trivial.
- **NOVELTY:** Both the maths and the physics reading are standard. A local minimum of a convex function is global (elementary convex analysis). The physics version, that the exact effective potential is convex and so has no false vacua, and that metastability analyses must therefore use the non-convex perturbative potential, is decades old. It goes back to Weinberg–Wu (1987) and the convexity/Maxwell-construction literature, and is covered in reviews. Plascencia–Tamarit, "Convexity, gauge-dependence and tunneling rates" (arXiv:1510.07613), states it directly: convexity of the effective action implies concavity of the effective potential, which "cannot have false vacua". Andreassen–Frost–Schwartz also discuss this issue in their own effective-potential papers.
- **Searches:** one search, "effective potential convexity metastable vacuum non-convex perturbative effective potential tunneling Weinberg Wu". The summaries below come from search-result snippets; I did not open the full papers.
  - [Convexity, gauge-dependence and tunneling rates (arXiv:1510.07613)](https://arxiv.org/pdf/1510.07613.pdf) / [ar5iv](https://ar5iv.arxiv.org/html/1510.07613)
  - [Vacuum Decay in Theories with Symmetry (hep-ph/9211314)](https://ar5iv.labs.arxiv.org/html/hep-ph/9211314)
  - [The Effective Potential, the Renormalisation Group and Vacuum Stability (hep-ph/0702295)](https://arxiv.org/pdf/hep-ph/0702295)
  - [Exact Schwinger Proper Time Renormalisation (arXiv:2311.12102)](https://arxiv.org/pdf/2311.12102)
  - [arXiv:1604.06090v2](https://arxiv.org/pdf/1604.06090v2)
- **Verdict:** Not worth keeping. It is a standard convex-analysis fact applied to a "local min but not global" input. It does not depend on decay, the wall speed or the lifetime, and the English overstates what the theorem says.
