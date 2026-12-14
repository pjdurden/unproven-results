# Continuous families of planar central configurations have constant shape

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [097-continuous-families-of-planar-central-configurations-have-co-try2.lean](097-continuous-families-of-planar-central-configurations-have-co-try2.lean)

## Result

Fix any number of bodies and any positive masses. Let a configuration γ(t) move continuously with a real parameter t, and suppose γ(t) is a central configuration for every t. Then its shape never changes. For each t there is a single factor c > 0 such that every mutual distance at time t is c times the same distance at time 0. So a planar central configuration cannot be continuously deformed into one of a different shape. A continuous family of central configurations can only rescale them, together with rigid motions.

## How it follows from the hypothesis

1. **Similarity scales distances uniformly.** If x(i) = a·R(y(i)) + b with a ≠ 0 and R a linear isometry, then x(i) − x(j) = a·R(y(i) − y(j)). Hence ‖x(i) − x(j)‖ = |a|·‖y(i) − y(j)‖ for all i, j (`norm_sub_of_similar`).
2. **Each distance ratio takes finitely many values.** The hypothesis gives a finite set S that meets every similarity class of central configurations. By step 1, the ratio ‖x(i) − x(j)‖ / ‖x(k) − x(l)‖ on a central configuration x equals the same ratio on its representative y in S. So the set of values of the ratio lies inside the image of the finite set S (`ratio_range_finite`).
3. **The ratio is continuous along the family.** Pick p ≠ q. Each γ(t) is injective, so ‖γ(t)(p) − γ(t)(q)‖ > 0 for every t. Each distance s ↦ ‖γ(s)(a) − γ(s)(b)‖ is continuous, being the norm of a difference of continuous coordinates. So f(t) = ‖γ(t)(i) − γ(t)(j)‖ / ‖γ(t)(p) − γ(t)(q)‖ is continuous on ℝ.
4. **A continuous real function with finite range is constant.** Suppose f(t) ≠ f(0). By the intermediate value theorem, the whole interval between f(0) and f(t) lies in the range of f. That interval is nondegenerate and so infinite, which contradicts step 2 (`const_of_finite_range`).
5. **Conclusion.** Since f(t) = f(0), we get d_ij(t) = c·d_ij(0) with c = d_pq(t)/d_pq(0) > 0. The same c works for every pair i, j. If there are fewer than two bodies, every mutual distance is 0 and c = 1 works.

## Why the hypothesis is needed

Without finiteness, nothing rules out a continuum of planar central configurations of different shapes for fixed positive masses. Compactness of the normalized set of central configurations is consistent with such a curve. A continuous family whose distance ratios vary is exactly a curve of this kind. Here the only thing that excludes it is the finiteness of the similarity classes, which turns continuity of each ratio into constancy (step 4). For general n and general positive masses in the plane, ruling out such curves without this input is an open problem.

```lean
/-- Rigidity of continuous families: along any continuous path of planar central
configurations for fixed positive masses, all mutual distances at time `t` are a
common positive multiple of those at time `0`, so the shape never changes. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ t, ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖γ t i - γ t j‖ = c * ‖γ 0 i - γ 0 j‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: YES.** The English says what Result says. For a continuous path γ: ℝ → (Fin n → Plane) of planar central configurations with fixed positive masses, there is for each t a constant c > 0 with every distance at time t equal to c times the matching distance at time 0. The phrase "together with rigid motions" is only commentary. Equal distance ratios already mean similarity up to isometry. The n < 2 case is handled. The English doesn't claim more than this.

**2. FROM_WILD: NO.** Result is the standard equivalent form of Smale's sixth problem, so it restates the hypothesis rather than following from it.
- Fix the scale and the center of mass, and divide out rotations and reflections. What remains of the central configurations for fixed masses is a semialgebraic set. Collisions are excluded by injectivity, and the set is bounded away from collisions, so it is compact.
- An infinite semialgebraic set contains a non-constant continuous arc, by the curve selection lemma or semialgebraic triangulation. That arc can be lifted to configurations and extended by constants to all of ℝ. It then breaks Result.
- So Result ⇒ Hypothesis, and the Lean proof shows Hypothesis ⇒ Result. The two are equivalent.
- "Finiteness" vs "no continuum" is exactly how the field treats the problem. Albouy–Kaloshin (Annals 2012) work by following a "potential continuum" of central configurations into the complex domain. Roberts' counterexample for masses (1,1,1,1,−1/4) is described as a "continuum of central configurations".
- The derivation adds only a generic step: a continuous real function with finite range is constant (intermediate value theorem). That says nothing about mechanics. The wild content is just carried across, and the conclusion is no weaker than the open problem.
- So it is a restatement, and under your rules that means NO.

**3. NOVELTY: KNOWN.** That finiteness of similarity classes rules out a continuous family of shapes is folklore, and it is built into how the problem is posed. Smale's problem and Albouy–Kaloshin's paper treat finiteness and the absence of a continuum as the same question for fixed masses. I did not find a source stating the exact lemma "infinitely many classes ⇒ a continuous path". It follows from the standard curve selection lemma in real algebraic geometry.

**Verdict: not worth keeping.** Result is Smale's sixth problem stated in its "no continuum" form, together with an intermediate value theorem step.

Search: "central configurations finiteness continuum semialgebraic Albouy Kaloshin" (standard mode).

Sources:
- [Albouy–Kaloshin, Finiteness of central configurations of five bodies in the plane (Annals 2012)](https://annals.math.princeton.edu/2012/176-1/p10)
- [On the finiteness of four-body central configurations (arXiv 2103.08906)](https://arxiv.org/pdf/2103.08906)
- [Toward finiteness of central configurations for the planar six-body problem (arXiv 2303.02853)](https://arxiv.org/pdf/2303.02853)
- [Finiteness of planar central configurations of five bodies with positive masses (arXiv 2610.28168)](https://arxiv.org/pdf/2610.28168)
- [Central Configurations with Unequal Masses: Finiteness in Several Exceptional Cases of Five Bodies (arXiv 2601.01165)](https://arxiv.org/pdf/2601.01165)
- [Smale's sixth problem for five bodies in the plane, with a proof formalized in Lean (arXiv 2610.13100)](https://arxiv.org/pdf/2610.13100)
- [Wikipedia: Central configuration](https://en.wikipedia.org/wiki/Central_configuration)
