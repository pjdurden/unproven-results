# Under Smale finiteness, central configurations cannot be deformed continuously except by similarity

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [097-under-smale-finiteness-central-configurations-cannot-be-defo-try2.lean](097-under-smale-finiteness-central-configurations-cannot-be-defo-try2.lean)

## Result
Fix any number n of bodies and any positive masses. Let t ↦ γ(t) be a continuous path through configuration space in which every γ(t) is a planar central configuration for these masses. Then every ratio of mutual distances, ‖x_i − x_j‖ / ‖x_k − x_l‖ with k ≠ l, has the same value at every time along the path. Equivalently, central configurations are shape-rigid: a central configuration can only be moved continuously through central configurations by moves that keep its shape.

## How it follows from the hypothesis
1. **Similarities keep distance ratios.** Suppose x_p = a·R(y_p) + b, where a ≠ 0 and R is a linear isometry. Then x_p − x_q = a·R(y_p − y_q), so ‖x_p − x_q‖ = |a|·‖y_p − y_q‖. The factor |a| ≠ 0 cancels in every ratio (lemma `ratio_similar`).
2. **The ratio is continuous along the path.** Let f(t) = ‖γ(t)_i − γ(t)_j‖ / ‖γ(t)_k − γ(t)_l‖. Each γ(t) is a central configuration, so it is injective. Since k ≠ l, the denominator is never zero, and f is continuous.
3. **Only finitely many values are possible.** The hypothesis gives a finite set S of representatives for these masses. Every γ(t) is similar to some y in S, so by step 1, f(t) equals the same ratio computed for y. The range of f therefore lies inside the image of the finite set S, so it is finite.
4. **A continuous function on ℝ with finite range is constant.** The range of f is preconnected because ℝ is connected. Suppose f(s) ≠ f(t). Then the range would contain the whole interval between them, and that interval is infinite. This contradicts step 3.

## Why the hypothesis is needed
Steps 1, 2 and 4 hold for every mass vector and use no physics. The only source of finiteness is the hypothesis. Without it, nothing known rules out a one-parameter family of non-similar central configurations for some positive masses. Such a family is a continuous path along which some distance ratio changes, which is exactly what the Result forbids. The finite sets of constants that can be proved without the hypothesis are the critical values of the potential on the inertia sphere. They control quantities like U²I, which stay constant along such a family anyway, so they say nothing about distance ratios. Ruling out continua of central configurations with positive masses is open for n ≥ 6, and for n = 5 with arbitrary masses.

```lean
/-- Shape rigidity of central configurations: along any continuous path of planar central
configurations for fixed positive masses, every ratio of two mutual distances is constant. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
      ∀ i j k l : Fin n, k ≠ l → ∀ s t : ℝ,
        ‖γ s i - γ s j‖ / ‖γ s k - γ s l‖ = ‖γ t i - γ t j‖ / ‖γ t k - γ t l‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says the same thing as `Result`. Every distance ratio ‖x_i−x_j‖/‖x_k−x_l‖ with k≠l is constant along any continuous path of central configurations, for fixed positive masses, and it claims nothing more. The title "cannot be deformed except by similarity" is a fair restatement, because mutual-distance ratios fix a planar configuration up to similarity. The cases n=0 and n=1 are trivial and cause no mismatch.
- **FROM_WILD: NO, because the Result is just a restatement of the hypothesis.** The deduction is the obvious one: a finite set of possible values, a continuous function on ℝ, so the function is constant. More importantly, the reverse direction also holds by standard real algebraic geometry. The set of central configurations, normalised (center of mass fixed, moment of inertia fixed, rotation fixed), is a real semialgebraic set. The map to the vector of distance ratios is semialgebraic. If there were infinitely many similarity classes, the image would have dimension at least 1. The curve selection lemma then gives a continuous arc of central configurations along which some ratio changes. Extend that arc by constants to get a path on all of ℝ that breaks `Result`. So `Result` ⇔ `Hypothesis`. "Finitely many" versus "no continuum" is a well-known reformulation of Smale's 6th problem. Roberts's negative-mass counterexample is stated as a continuum for exactly this reason, and the Albouy–Kaloshin-style proofs work by ruling out continua. The hypothesis is used in full, but only to restate itself in a slightly weaker-looking form that is actually equivalent. No new mathematics comes out of it.
- **NOVELTY: KNOWN.** That finiteness fails exactly when there is a continuum is folklore in this literature: Roberts's continuum for n=5 with mixed-sign masses, the Hampton–Moeckel finiteness result for n=4, and Albouy–Kaloshin's generic finiteness for n=5. The search did not find one paper stating "finite ⇔ no continuous path" as a single theorem. I'm relying on the standard curve-selection argument above for that step.
- **Side note.** One search result has the title "Finiteness of planar central configurations of five bodies with positive masses" (arXiv 2610.28168, Oct 2026). I only saw the title, not the paper. If it proves what the title says, the "open for n=5" claim in the write-up may be outdated.
- **Searches:** "finiteness central configurations equivalent no continuum semialgebraic Albouy Kaloshin".

Sources:
- [Albouy–Kaloshin, Annals 2012](https://annals.math.princeton.edu/2012/176-1/p10)
- [On the finiteness of four-body central configurations](https://arxiv.org/pdf/2103.08906)
- [New equations for central configurations and generic finiteness](https://www.ams.org/proc/2017-145-07/S0002-9939-2017-13427-3/)
- [Toward finiteness for the planar six-body problem](https://arxiv.org/pdf/2303.02853)
- [Finiteness of planar CCs of five bodies with positive masses (arXiv 2610.28168)](https://arxiv.org/pdf/2610.28168)
- [arXiv 1508.06593](https://pdf.arxiv.org/pdf/1508.06593)
