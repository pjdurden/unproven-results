# Continuous families of planar central configurations have constant shape

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [097-continuous-families-of-planar-central-configurations-have-co-try1.lean](097-continuous-families-of-planar-central-configurations-have-co-try1.lean)

## Result
Fix any number n of bodies and any positive masses. Let t ↦ x(t) be a continuous one-parameter family of planar configurations, where every x(t) is a central configuration for those masses. Then every ratio of mutual distances ‖x_i − x_j‖ / ‖x_k − x_l‖ stays the same for all t. So central configurations are rigid: you cannot continuously deform one into a different shape while it stays a central configuration.

## How it follows from the hypothesis
1. **Distance ratios are similarity invariants.** If y = a·R(x) + b with a ≠ 0 and R a linear isometry, then ‖y_p − y_q‖ = |a|·‖x_p − x_q‖. Each ratio ‖y_i − y_j‖/‖y_k − y_l‖ therefore equals the same ratio for x, because the factor |a| ≠ 0 cancels (`ratio_similar`).
2. **Apply the hypothesis.** For the given masses it gives a finite set S of representatives, and every central configuration is similar to some element of S. By step 1, the ratio function f(t) = ‖x(t)_i − x(t)_j‖/‖x(t)_k − x(t)_l‖ only takes values in the image of S under the ratio map. That image is a finite set of reals.
3. **Degenerate case.** If k = l, both sides of the claimed equality are 0 (division by zero in Lean), so there is nothing to prove.
4. **Continuity.** If k ≠ l, the bodies of each central configuration sit at distinct points, so the denominator never vanishes. This makes f continuous on ℝ.
5. **Intermediate value argument.** Suppose f(s) ≠ f(t). By the intermediate value theorem, f attains every value in the nondegenerate interval between f(s) and f(t). That interval is infinite, but it lies inside the finite set from step 2. This is a contradiction, so f(s) = f(t).

## Why the hypothesis is needed
Whether positive masses can have a continuum of central configurations is exactly what is unresolved: the hypothesis is the only thing that rules it out. Without finiteness up to similarity, nothing stops a whole curve of pairwise non-similar central configurations from existing. Such a curve would be a continuous family along which some distance ratio changes, and the Result would fail. The Result uses the hypothesis for every n and every list of positive masses, and it cannot be obtained from the cases known so far (Euler and Lagrange for three bodies, and the four-body case).

```lean
/-- Rigidity of central configurations: along any continuous one-parameter family of
planar central configurations for fixed positive masses, every ratio of mutual distances
is constant, so the shape never changes. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ (i j k l : Fin n) (s t : ℝ),
          ‖γ s i - γ s j‖ / ‖γ s k - γ s l‖ = ‖γ t i - γ t j‖ / ‖γ t k - γ t l‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what the Lean Result says. The only gap is the case k = l. There Lean's division by zero makes both sides 0, so the statement holds trivially, and the English proof sketch says so. That is harmless.
- **Why FROM_WILD is NO: the Result is the hypothesis restated.** Fix n and the masses, and normalize away translation, rotation and scale. The central configurations then form a semialgebraic set: they are defined by polynomial equations once you clear the ‖·‖³ terms, and lie in the open set where no two bodies collide. A semialgebraic set has finitely many connected components, and each component is connected by semialgebraic arcs. So infinitely many similarity classes would give a continuous arc of non-similar central configurations. Along that arc some ratio of mutual distances must change, because in the plane the distance ratios determine the shape up to similarity. So for each n and each mass vector, the Result holds exactly when finiteness holds. "No continuum of central configurations" is the usual alternative wording of Smale's 6th problem, as in Albouy–Kaloshin's discussion of continua and Roberts' continuum with a negative mass. The derivation goes the easy way: a finite set of values plus a continuous function plus the intermediate value theorem. It uses the hypothesis fully, but it proves nothing new. The note's claim that the Result "cannot be obtained from known cases" is true only because the Result is the open problem itself.
- **Not a weakening worth keeping.** Proving the Result outright would essentially prove Smale's 6th problem in the plane, so the implication adds no content.
- **Novelty.** The rigidity / no-continuum form of the problem is standard in the literature. A 2026 preprint (unverified) claims finiteness for all positive masses with n = 5, with a Lean formalization. For each n and mass vector, the Result follows from finiteness in the same easy way.
- **Sources:** [Albouy–Kaloshin, Annals 2012](https://annals.math.princeton.edu/2012/176-1/p10), [Smale's 6th problem for generic masses (arXiv 2301.02305)](https://arxiv.org/html/2301.02305v2), [arXiv 2303.02853](https://web3.arxiv.org/pdf/2303.02853), [arXiv 2610.13100](https://arxiv.org/pdf/2610.13100), [arXiv 2610.16107](https://arxiv.org/pdf/2610.16107), [arXiv 2610.28168](https://arxiv.org/pdf/2610.28168), [Wikipedia: Smale's problems](https://en.wikipedia.org/wiki/Smale%27s_problems).
- **Verdict:** discard.
