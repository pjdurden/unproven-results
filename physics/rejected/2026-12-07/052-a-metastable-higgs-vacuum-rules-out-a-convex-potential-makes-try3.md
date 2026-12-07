# A metastable Higgs vacuum rules out a convex potential, makes past survival almost certain, and makes decay almost certain within 10^141 years

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-rules-out-a-convex-potential-makes-try3.lean](052-a-metastable-higgs-vacuum-rules-out-a-convex-potential-makes-try3.lean)

## Result
Assume the Higgs vacuum is metastable, as the hypothesis states. Let P(T) = exp(−Γ T⁴) be the probability that no bubble nucleates in a four-volume T⁴. Then all of the following hold:

1. The Standard-Model effective potential V is not convex.
2. Take a four-volume of (2·10¹⁰ yr)⁴, which is larger than our whole past light cone. Over it, P > 1 − 10⁻⁵¹⁰. So the fact that we have survived until now is no evidence against metastability.
3. Over that same four-volume, P < 1. The risk of decay is tiny, but it is strictly positive.
4. Over a four-volume of (10¹⁴¹ yr)⁴, P < 10⁻⁴. So decay within it is more than 99.99% certain.

## How it follows from the hypothesis
1. Our vacuum v is a local minimum of V. Metastability gives a field value φ with V(φ) < V(v). If V were convex on ℝ, its local minimum would also be a global minimum, which would give V(v) ≤ V(φ). That contradicts V(φ) < V(v), so V is not convex.
2. The remaining steps use a general base b > 4 and then set b = 10. The lifetime satisfies Γτ⁴ = 1 and b¹³⁸ ≤ τ ≤ b¹⁴⁰, with Γ > 0. Take fourth powers of the bounds and multiply by Γ. This gives Γ·(b¹³⁸)⁴ ≤ 1 ≤ Γ·(b¹⁴⁰)⁴.
3. Let x = Γ(2b¹⁰)⁴ and y = Γ(b¹³⁸)⁴. Then x = y·r, where r = 16/b⁵¹². Since b² > 16, r < 1/b⁵¹⁰. Since y ≤ 1, x < 1/b⁵¹⁰. The bound e^(−x) ≥ 1 − x then gives P > 1 − b⁻⁵¹⁰.
4. Since Γ > 0, x > 0, and so e^(−x) < 1.
5. Let y′ = Γ(b¹⁴¹)⁴ and z = Γ(b¹⁴⁰)⁴. Then y′ = z·b⁴ with z ≥ 1, so y′ ≥ b⁴. Since e^(y′) ≥ 1 + y′ > b⁴, we get e^(−y′) < b⁻⁴.
6. Setting b = 10 gives parts 2 to 4. Part 1 comes from step 1.

## Why the hypothesis is needed
Each part depends on a different piece of the hypothesis:
- Part 1 needs a vacuum lower than ours.
- Parts 3 and 4 need a nonzero decay rate.
- The numbers in parts 2 and 4 come from the lifetime window around 10¹³⁹ yr.

The counterexample is a World whose potential has the same metastable shape but whose decay rate Γ is 0. The World axioms allow this. In that world P(10¹⁴¹) = 1, so part 4 fails.

```lean
/-- Probability that no true-vacuum bubble nucleates in a four-volume `T^4` (yr^4). -/
def noBubbleProb (w : World) (T : ℝ) : ℝ := Real.exp (-(w.Γ * T ^ 4))

/-- The potential is not convex; survival over a four-volume exceeding our past light cone
has probability above `1 - 10^(-510)` but below 1; and within `(10^141 yr)^4` decay is
more than 99.99% certain. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  1 - 1 / (10 : ℝ) ^ 510 < noBubbleProb w (2 * 10 ^ 10) ∧
  noBubbleProb w (2 * 10 ^ 10) < 1 ∧
  noBubbleProb w (10 ^ 141) < 1 / (10 : ℝ) ^ 4
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Why MATCH is NO:** Parts 1, 3 and 4 match the Lean `Result`. Part 2 doesn't. The English draws a conclusion: "the fact that we have survived until now is no evidence against metastability." That inference about evidence is not in `Result`. `Result` only gives a numeric bound on exp(−Γ·(2·10¹⁰)⁴). The phrase "larger than our whole past light cone" is also outside the formal statement. It is roughly true, since (2·10¹⁰)⁴ is greater than (1.38·10¹⁰)⁴, but it is still extra. Because the English says more than `Result`, the answer is NO.
- **Why FROM_WILD is NO:** None of the result depends on the physics of Higgs metastability.
  - Part 1 is basic convex analysis: a convex function's local minimum is a global one. It uses only the conjunct "∃φ, V φ < V v" and the modelling axiom `v_localMin`. Any potential with a lower point than a local minimum would give the same result.
  - Parts 2–4 are just arithmetic on the hypothesis' own numbers (Γτ⁴ = 1 with τ between 10¹³⁸ and 10¹⁴⁰), plus the inequality eˣ ≥ 1 + x. This restates the assumed lifetime as survival probabilities, with Γ > 0 giving P < 1. For example, any "lifetime ≈ 10¹³⁹ yr" decay law would give the same numbers.
  - Nothing uses the SM potential, the wall-speed limit, or anything particular to tunnelling. The hypothesis is only plugged in as given.
- **Why NOVELTY is KNOWN:** One search confirmed the 10¹³⁹-year lifetime and the bound of more than 10⁵⁸ years at 95% confidence from Andreassen–Frost–Schwartz. That we have survived, given such a lifetime, is standard textbook reasoning. It is implicit in all the metastability literature, e.g. Degrassi et al. 2012 and Buttazzo et al. 2013. Non-convexity of a metastable potential is trivial. The search did not find the specific 10⁻⁵¹⁰ past-light-cone figure in that paper, but it is just arithmetic on the cited lifetime. There is nothing new to keep.
- **Verdict:** Discard. It is a correct but trivial rewording of the hypothesis' own numbers.

Sources:
- [arXiv:1707.08124 (abstract, v2)](https://arxiv.org/abs/1707.08124v2)
- [arXiv:1707.08124 (PDF)](https://web3.arxiv.org/pdf/1707.08124)
- [Harvard HETG, "The Complete Lifetime of the Standard Model"](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model)
