# A metastable Higgs vacuum forces a non-convex effective potential and makes a decay so far extremely unlikely but not impossible

- Hypothesis: #52 The vacuum is false and will decay ([file](../../hypotheses/052-the-vacuum-is-false-and-will-decay.md), [Lean](../../formal/H052.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean](052-a-metastable-higgs-vacuum-forces-a-non-convex-effective-pote-try1.lean)

## Result
Suppose the electroweak vacuum is metastable in the Andreassen–Frost–Schwartz sense. Two things then follow.

1. **The potential is not convex.** The Standard-Model effective potential `V`, extrapolated with no new physics, is not a convex function of the Higgs field. This matters physically because the exact quantum effective potential is always convex. So the potential that describes the decay has to be the non-convex, renormalisation-group-improved one, not its convex envelope.
2. **A bubble so far is possible but nearly ruled out.** Take a past light-cone four-volume of size T⁴, where T = 1.4 × 10¹⁰ years (the age of the universe, rounded up). The expected number of true-vacuum bubbles in that volume, Γ·T⁴, is strictly positive and smaller than 10⁻⁵⁰⁰.

## How it follows from the hypothesis
1. The hypothesis gives a field value φ with `V φ < V v`, a rate `Γ > 0`, and a lifetime `τ > 0` with `Γ τ⁴ = 1` and `τ ≥ 10¹³⁸`.
2. Non-convexity: on ℝ, a local minimum of a convex function is always a global minimum. Mathlib states this as `IsMinOn.of_isLocalMin_of_convex_univ`. The World assumes `v` is a local minimum. If `V` were convex, then `V v ≤ V φ` would hold for every φ, which contradicts `V φ < V v`.
3. Positivity: `Γ > 0` and `T > 0`, so `Γ T⁴ > 0`.
4. Comparing scales: let x be any positive real with `38416 < x¹⁶`. Then `(14x⁹)⁴ x⁵⁰⁰ = 38416 x⁵³⁶ < x¹⁶ x⁵³⁶ = (x¹³⁸)⁴`. Taking x = 10 gives `T⁴ · 10⁵⁰⁰ < (10¹³⁸)⁴ ≤ τ⁴`.
5. Smallness: let `A = T⁴ 10⁵⁰⁰`. From `Γ τ⁴ = 1` we get `(Γ A) τ⁴ = A`. If `Γ A ≥ 1`, then `τ⁴ ≤ (Γ A) τ⁴ = A < τ⁴`, which is a contradiction. So `Γ T⁴ 10⁵⁰⁰ < 1`.

## Why the hypothesis is needed
Take a World where `V ≡ 0`, `Γ = 0`, and the wall speed is zero. It satisfies every World axiom: a constant function has a local minimum everywhere, and the no-decay axiom holds trivially. In that World `V` is convex, so the Result fails. Each part of the Result depends on a different part of the claim:
- Non-convexity comes from the claim that a lower state exists, together with the local-minimum assumption.
- The bound Γ·T⁴ < 10⁻⁵⁰⁰ comes from the quoted lifetime of about 10¹³⁹ years.
- Positivity comes from Γ > 0.

```lean
/-- Age of the universe, rounded up: 1.4 × 10¹⁰ years. -/
def ageOfUniverse : ℝ := 14 * 10 ^ 9

/-- The effective potential is not convex, and the expected number of decay bubbles in
a four-volume of size (age of universe)⁴ is positive but below 10⁻⁵⁰⁰. -/
def Result (w : World) : Prop :=
  ¬ ConvexOn ℝ Set.univ w.V ∧
  0 < w.Γ * ageOfUniverse ^ 4 ∧
  w.Γ * ageOfUniverse ^ 4 * (10 : ℝ) ^ 500 < 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says three things: V is not convex, Γ·T⁴ > 0, and Γ·T⁴·10⁵⁰⁰ < 1. The English claim states those same three things. The extra text (the exact effective potential is convex, so the decay must use the RG-improved potential rather than its convex envelope; T⁴ as a past light-cone four-volume) is commentary. It adds nothing to the formal statement, so it passes, just barely.
- **From the wild part: no.** All three parts come from basic maths or are the hypothesis restated.
  - **Non-convexity** follows from a textbook fact: a convex function's local minimum is also its global minimum. The local-minimum condition is a modelling assumption in World, and the hypothesis supplies some φ with V φ < V v. Together these say "the potential has a non-global local minimum". That is the definition of a false vacuum, so "the potential is not convex" says the same thing again. It doesn't depend on Standard Model physics.
  - **Positivity** is the hypothesis term Γ > 0 multiplied by the positive constant T⁴.
  - **The smallness bound** is arithmetic on numbers the hypothesis already fixes. From Γτ⁴ = 1 and τ ≥ 10¹³⁸ we get Γ ≤ 10⁻⁵⁵², and T⁴ ≈ 3.8·10⁴⁰, so Γ·T⁴ ≲ 10⁻⁵¹¹ < 10⁻⁵⁰⁰. This only rewrites the lifetime as a rate over the age of the universe, (T/τ)⁴. None of it uses the physics claim (the SM running couplings, the instanton calculation, or the wall speed tending to 1). The wall-speed clause isn't used at all.
  - **The "Why the hypothesis is needed" part** only shows that the hypothesis is used, not that it matters. The counterexample (V ≡ 0, Γ = 0) fails Result simply because it has no false vacuum and no positive rate.
- **Novelty: known.**
  - The claim that decay within our past light cone is negligible is the standard way metastability is read. The rate is integrated over the past light-cone volume and the result is required to be well below 1. Examples: the review arXiv:1809.06923 and arXiv:2304.08542, which uses V_P ≈ 0.15/H₀⁴.
  - The perturbative/RG-improved potential being non-convex while the exact effective potential is convex is also a long-known point. It is discussed in hep-ph/0702295 (Ellis et al.), Branchina–Faivre, and the review arXiv:2205.03140.
  - My searches did not confirm the exact 10¹³⁹-year figure (the snippets were garbled). That doesn't affect the verdict, because the Result only does arithmetic on whatever number the hypothesis supplies.
- **Searches run:** "electroweak vacuum metastability probability of decay in our past light cone…Andreassen Frost Schwartz" and "Higgs effective potential convexity metastability non-convex convex envelope vacuum decay".
- **Verdict:** not worth keeping. It's a restatement plus unit conversion, decorated with physics commentary.

Sources:
- [arXiv:1707.08124 (Andreassen–Frost–Schwartz)](https://web3.arxiv.org/pdf/1707.08124)
- [Cosmological Aspects of Higgs Vacuum Metastability, arXiv:1809.06923](https://arxiv.org/pdf/1809.06923)
- [Gravity-improved metastability bounds for the Type-I Seesaw, arXiv:2304.08542](https://arxiv.org/pdf/2304.08542)
- [The Effective Potential, the RG and Vacuum Stability, hep-ph/0702295](https://arxiv.org/pdf/hep-ph/0702295)
- [False vacuum decay: an introductory review, arXiv:2205.03140](https://arxiv.org/pdf/2205.03140)
- [Renormalization Group Flow of the Higgs Potential, arXiv:1708.04305](https://arxiv.org/pdf/1708.04305)
- [Khoury–Steingasser, arXiv:2108.09315](https://pdf.arxiv.org/pdf/2108.09315)
