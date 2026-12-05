# Planar central configurations admit no continuous change of shape

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [097-planar-central-configurations-admit-no-continuous-change-of-try2.lean](097-planar-central-configurations-admit-no-continuous-change-of-try2.lean)

## Result

Fix any positive masses m₁, …, mₙ. Take any continuous one-parameter family t ↦ γ(t) of planar configurations, t ∈ ℝ, where every γ(t) is a central configuration for these masses. Then the shape of γ(t) never changes: every ratio of mutual distances stays constant. In cross-multiplied form, which needs no nonzero-denominator side conditions, for all bodies i, j, k, l and all times t, s:

‖γ_t(i) − γ_t(j)‖ · ‖γ_s(k) − γ_s(l)‖ = ‖γ_s(i) − γ_s(j)‖ · ‖γ_t(k) − γ_t(l)‖.

So the family can only rotate, translate and rescale one fixed shape. No continuous deformation can take one central configuration through a continuum of different shapes.

## How it follows from the hypothesis

1. **Similarity preserves distance ratios** (`ratio_eq_of_similar`). If x(p) = a·R(y(p)) + b with a ≠ 0 and R a linear isometry, then ‖x(p) − x(q)‖ = |a|·‖y(p) − y(q)‖. Hence ‖x(i) − x(j)‖ / ‖x(k) − x(l)‖ equals the same ratio for y. The factor |a| cancels, and this holds even when the denominator vanishes.
2. **Case k = l.** Both sides are 0.
3. **Case k ≠ l.** Since each γ(t) is injective, ‖γ_t(k) − γ_t(l)‖ ≠ 0 for every t. So g(t) = ‖γ_t(i) − γ_t(j)‖ / ‖γ_t(k) − γ_t(l)‖ is a continuous real function on ℝ.
4. The hypothesis gives a finite set S such that each γ(t) is similar to some y ∈ S. By step 1, g(t) is the ratio computed on that y. So the range of g lies in the image of the finite set S, and is therefore finite.
5. **Intermediate value theorem.** If g(t) ≠ g(s), the whole interval between them lies in the range of g. A nondegenerate real interval is infinite, which contradicts step 4. So g(t) = g(s).
6. Clearing the two nonzero denominators gives the cross-multiplied identity.

## Why the hypothesis is needed

Without finiteness, nothing stops a continuum of central configurations with fixed masses whose shapes vary continuously. Such a continuum is exactly what the conjecture rules out, and for general n nobody knows how to exclude it. Continua do exist once a negative mass is allowed (Roberts' 5-body example), so positivity together with the global finiteness statement is what drives the argument. The proof uses finiteness in a topological way: a finite set of shapes combined with the connectedness of a parameter interval forbids any motion between shapes. Unconditionally this is only known for small n.

```lean
/-- Rigidity of central configurations under continuous deformation: for positive masses,
along any continuous one-parameter family of planar central configurations, all ratios of
mutual distances are constant (stated in cross-multiplied form). -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ → (∀ t, IsCentralConfiguration m (γ t)) →
      ∀ (i j k l : Fin n) (t s : ℝ),
        ‖γ t i - γ t j‖ * ‖γ s k - γ s l‖ = ‖γ s i - γ s j‖ * ‖γ t k - γ t l‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as `Result`: positive masses, a continuous path γ defined on all of ℝ, every γ(t) is a planar central configuration, and all distance ratios stay constant, written in cross-multiplied form. The extra sentence "only rotate, translate and rescale one fixed shape" says a little more than `Result`, but it is a correct reading. In the plane, injectivity plus constant distance ratios gives similarity, and continuity rules out flipping to the mirror image. There is no real overreach.
- **From wild (NO).** `Result` is a restatement of the hypothesis, not something that rests on its wild part. The proof only uses "a finite set of shapes plus a connected parameter line gives a constant shape," which is soft topology (the intermediate value theorem). The reverse direction is also standard. Fix the masses and normalize away similarity. The central configurations then form a semialgebraic set, cut out by polynomial equations and inequalities after clearing the cube-root distance terms. An infinite semialgebraic set contains a non-constant semialgebraic arc (the curve selection lemma). You can lift that arc to a continuous γ with changing shape, and in the plane a change of shape changes some distance ratio. So `Result` is essentially equivalent to Smale's 6th problem, just phrased as "no continuum."
  - The literature already treats finiteness this way. Roberts' counterexample with a negative mass is exactly a continuum. Albouy–Kaloshin's method assumes infinitely many normalized central configurations and extracts a "singular sequence" from them.
  - `Result` also can't be checked independently for n ≥ 6 with general masses, so it is no more established than the hypothesis.
  - Under the rules, a restatement or weak reformulation counts as NO.
- **Novelty (KNOWN).** "Finiteness fails exactly when there is a continuum of central configurations" is the standard way the problem is framed. That framing is behind Roberts' continuum example and Moeckel's and Albouy–Kaloshin's ways of excluding continua or limits of infinite families. I didn't find this exact "continuous family ⇒ constant ratios" statement as a separate theorem. That is because it is an immediate corollary of finiteness and is equivalent to it up to standard real-algebraic geometry. It is not a new result.
- **Searches:** "central configurations finiteness equivalent no continuum semialgebraic curve selection Albouy Kaloshin." That search didn't turn up a source naming the curve selection lemma explicitly, so that step is my own argument from standard real-algebraic geometry.
- **Verdict:** not worth keeping. It is the open problem restated in topological form, with a trivial deduction from the hypothesis.

Sources:
- [Albouy–Kaloshin, Finiteness of central configurations of five bodies in the plane (Annals 2012)](https://annals.math.princeton.edu/2012/176-1/p10)
- [On the finiteness of four-body central configurations (arXiv 2103.08906)](https://arxiv.org/pdf/2103.08906)
- [Toward finiteness of central configurations for the planar six-body problem (arXiv 2303.02853)](https://arxiv.org/pdf/2303.02853)
- [Dias, New equations for central configurations and generic finiteness (PAMS 2017)](https://www.ams.org/proc/2017-145-07/S0002-9939-2017-13427-3/)
- [arXiv 1508.06593](https://pdf.arxiv.org/pdf/1508.06593)
- [Finiteness of planar central configurations of five bodies with positive masses (arXiv 2610.28168)](https://arxiv.org/pdf/2610.28168)
- [Central Configurations with Unequal Masses: Finiteness in Several Exceptional Cases of Five Bodies (arXiv 2601.01165)](https://arxiv.org/pdf/2601.01165)
- [The Veronese Geometry of Dziobek Configurations and Generic Finiteness for Homogeneous Potentials (arXiv 2601.07962)](https://arxiv.org/html/2601.07962v1)
- [Wikipedia: Central configuration](https://en.wikipedia.org/wiki/Central_configuration)
