# A metastable Higgs vacuum means the effective potential is not convex, and no bubble has nucleated in our past light cone

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-means-the-effective-potential-is-n-try1.lean](052-a-metastable-higgs-vacuum-means-the-effective-potential-is-n-try1.lean)

## Result
Assume the electroweak vacuum is metastable in the Andreassen–Frost–Schwartz sense. Then two things follow.

1. **The potential is not convex.** The extrapolated Standard Model effective potential `V` cannot be a convex function on the whole real line. This matters because the exact quantum effective potential (the Legendre-transformed effective action) is always convex. Metastability therefore only makes sense for the RG-improved potential, which is not convex.
2. **The expected number of bubbles so far is tiny.** Take the four-volume of our past light cone over the age of the universe, about `(1.4 × 10^10 yr)^4`. The expected number of true-vacuum bubbles nucleated inside it is at most `10^-500`. In formula form: `Γ · (14·10^9)^4 · 10^500 ≤ 1`.

## How it follows from the hypothesis
1. The hypothesis gives a field value `φ` with `V φ < V v`. The World axioms say `v` is a local minimum of `V`. So there is an `ε > 0` with `V v ≤ V y` whenever `|y - v| < ε`.
2. Since `V φ < V v`, we know `φ ≠ v`, so `d = |φ - v| > 0`. Set `t = ε/(ε + d)`. Then `0 < t < 1` and `t·d < ε`.
3. The point `y = (1-t)v + tφ` satisfies `|y - v| = t·d < ε`. By the local-minimum property, `V v ≤ V y`.
4. Suppose `V` were convex. Then `V y ≤ (1-t)V v + t V φ`. Because `t > 0` and `V φ < V v`, the right side is strictly less than `V v`. This contradicts step 3, so `V` is not convex.
5. The hypothesis also gives a lifetime `τ ≥ 10^138` with `Γ τ^4 = 1`. Raising the bound to the fourth power gives `(10^138)^4 ≤ τ^4`.
6. Arithmetic: `(14·10^9)^4 ≤ 10^41`. So `(14·10^9)^4 · 10^500 ≤ 10^541 ≤ 10^552 = (10^138)^4`.
7. Multiply steps 6 and 5 by `Γ ≥ 0`. This gives `Γ (14·10^9)^4 10^500 ≤ Γ (10^138)^4 ≤ Γ τ^4 = 1`.

## Why the hypothesis is needed
Without metastability, nothing stops the potential from being convex. Consider a world with a constant potential, `Γ = 0` and wall speed `0`. It meets every World axiom, and its potential is convex, so the Result fails there. The non-convexity comes entirely from the claimed lower state sitting next to a local minimum. The bubble-count bound comes from the claimed lifetime of at least `10^138` years. The World axioms alone put no bound on `Γ`.

```lean
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧ w.Γ * (14 * 10 ^ 9 : ℝ) ^ 4 * 10 ^ 500 ≤ 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English title overclaims. It says "no bubble has nucleated in our past light cone," but `Result` only gives an upper bound on the expected number of bubbles: Γ·(1.4×10¹⁰)⁴ ≤ 10⁻⁵⁰⁰. That bound is not a statement that none nucleated, and the four-volume of the past light cone is only approximated by T⁴. The English also adds things `Result` does not contain: that the exact effective potential is always convex, and that metastability "only makes sense" for the RG-improved potential. The numbered body text matches `Result` more closely, but the headline claim does not.
- **FROM_WILD, part 1 (non-convexity).** This is a textbook fact: a convex function with a local minimum has that point as a global minimum. Here the local minimum is supplied by the modelling assumption `v_localMin`. The hypothesis contributes only "∃φ with V φ < V v", which is just the definition of not being a global minimum. No physics of the wild claim is used: not Γ>0, not the wall speed, not the SM potential. In fact the world axioms say nothing about convexity, and any potential with a local minimum that isn't global gives the same result.
- **FROM_WILD, part 2 (bubble bound).** This is the hypothesis's τ ≥ 10¹³⁸ with Γτ⁴ = 1, rescaled by arithmetic. (10¹³⁸)⁴ = 10⁵⁵² is far larger than 10⁵⁴¹, so the bound has a lot of slack and is essentially a restatement of the lifetime claim. The physical content (lifetime ≈ 10¹³⁹ yr) is copied in, not derived. The conjunction is therefore one standard lemma plus a unit conversion, and neither part tests the wild claim.
- **NOVELTY, convexity.** It is standard that the exact (Legendre-transform) effective potential is convex while perturbative or RG-improved potentials are not. Weinberg and Wu interpret the non-convex region through decay. See Einhorn & Jones' review [hep-ph/0702295](https://arxiv.org/abs/hep-ph/0702295) and [hep-th/0503188](https://arxiv.org/pdf/hep-th/0503188), plus the related papers [hep-ph/9811438](https://arxiv.org/pdf/hep-ph/9811438v2) and [hep-ph/9902264](https://arxiv.org/pdf/hep-ph/9902264).
- **NOVELTY, bubble bound.** The point that a lifetime of about 10¹³⁹ yr makes decay inside our past light cone negligible is the standard reading of AFS. See [arXiv:1707.08124](https://arxiv.org/abs/1707.08124), [the journal-version PDF on INSPIRE](https://inspirehep.net/files/8e3cc76a81085ebf42d4f4d5868a4951), and [the Harvard summary](https://hetg.physics.harvard.edu/news/complete-lifetime-standard-model).
- **Lifetime discrepancy.** Search snippets showed a lifetime of 10¹⁶¹ yr for arXiv v4, versus 10¹³⁹ in the journal version. I didn't check which is current. With 10¹⁶¹ the bound would hold even more easily.
- **Searches run:** "Andreassen Frost Schwartz … 10^139 … past light cone" and "effective potential convex Legendre transform metastability RG-improved non-convex".
- **Verdict:** Not worth keeping. It is a trivial lemma plus a restated input, and the title overclaims.
