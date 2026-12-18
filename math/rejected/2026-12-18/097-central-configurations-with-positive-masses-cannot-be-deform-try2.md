# Central configurations with positive masses cannot be deformed continuously

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [097-central-configurations-with-positive-masses-cannot-be-deform-try2.lean](097-central-configurations-with-positive-masses-cannot-be-deform-try2.lean)

## Result
Fix any number of bodies n and any positive masses. Let a configuration of the bodies move continuously in time, t ↦ γ(t), and suppose it is a central configuration at every moment. Then for any bodies i, j, k, l, the ratio of mutual distances ‖γ(t)ᵢ − γ(t)ⱼ‖ / ‖γ(t)ₖ − γ(t)ₗ‖ is the same for all t. So a continuous motion through central configurations never changes the shape: every ratio of mutual distances stays fixed. No continuous family of central configurations can change shape.

## How it follows from the hypothesis
1. **Similarity invariance.** Suppose y and x are similar, with xᵢ = a·R(yᵢ) + b. Then xₚ − x_q = a·R(yₚ − y_q), so ‖xₚ − x_q‖ = |a|·‖yₚ − y_q‖. The factor |a| ≠ 0 cancels in every ratio. So similar configurations have the same distance-ratio table (`distRatio_similar`).
2. **Finitely many tables.** The hypothesis gives a finite set S of representatives. Every central configuration is similar to some y ∈ S. By step 1, its table is in the image of S under `distRatio`, and that image is finite.
3. **Finitely many values along the path.** Fix i, j, k, l. The real function f(t) = ratio(i, j, k, l) of γ(t) only takes values from the finite set of tables in step 2, so its range is finite.
4. **Continuity.** If k = l, the denominator is 0 and f is identically 0. If k ≠ l, each γ(t) is injective (this is part of being a central configuration), so the denominator is never 0. Then f is a quotient of continuous norms with a denominator that never vanishes, so f is continuous.
5. **Connectedness.** A continuous function on ℝ has a preconnected range. If f(s) ≠ f(t), the range would contain the whole interval between them, which is infinite. That contradicts step 3, so f is constant.

## Why the hypothesis is needed
The hard part of Smale's sixth problem is ruling out a continuous curve of central configurations that are not similar to one another. For n ≥ 6 bodies in the plane, no known result excludes such a curve for every choice of positive masses. The proof uses no geometry of the Newtonian equations beyond injectivity. All of the rigidity comes from the finiteness claim together with the connectedness of ℝ.

```lean
/-- The table of all ratios of mutual distances of a configuration. -/
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- Rigidity: for positive masses, any continuous motion through central
configurations keeps every ratio of mutual distances constant. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ s t, distRatio (γ s) = distRatio (γ t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches the Lean `Result`: positive masses, any continuous path through planar central configurations, and every distance ratio stays constant. There is one small mismatch. When k = l, Lean evaluates 0/0 as 0, so that ratio is trivially constant. The English "for any i, j, k, l" says nothing about this case. That is harmless.
- **Why FROM_WILD is NO.** The Result is essentially a restatement of the Hypothesis.
  - The step from Hypothesis to Result is a standard remark: a set that is finite modulo similarity cannot contain a non-constant path, because ℝ is connected. None of the "wild" content does any work beyond being finite.
  - The converse is close to classical too:
    - Central configurations, once normalized (say, fixed size and center of mass), form a semialgebraic set.
    - Shub's lemma keeps them bounded away from collisions, so that normalized set is compact.
    - A compact semialgebraic set is finite exactly when it contains no curve of distinct points. Curve selection then gives a continuous path along which the shape changes.
  - So "no continuous shape-changing family" is the usual way of stating Smale's 6th problem, not a new consequence of it. The literature already treats finiteness as the question of ruling out continua. Roberts' continuum of 5-body central configurations with one negative mass is the standard example of why positive masses matter.
  - The derivation is a trivial instantiation of the Hypothesis plus connectedness. As the claim itself admits, it uses "no geometry of the Newtonian equations beyond injectivity". The Result has no independent content.
- **Novelty.** The finiteness / no-continuum framing is standard. See Moeckel's work on generic finiteness and the Hampton–Moeckel and Hampton–Jensen finiteness results for 4 and 5 bodies. Searching found no new consequence here. This is the known equivalent form of the problem.
- **Verdict:** not worth keeping.

Sources:
- [Moeckel, New equations for central configurations and generic finiteness (arXiv)](https://arxiv.org/pdf/1508.06593)
- [Same paper, Proc. AMS](https://www.ams.org/proc/2017-145-07/S0002-9939-2017-13427-3/)
- [Hampton–Jensen, spatial 5-body finiteness (Celest. Mech.)](https://link.springer.com/article/10.1007/s10569-010-9328-9)
- [Continuous families of central configurations for even-power potentials](https://arxiv.org/pdf/2610.04136)
- [Finiteness of Dziobek CCs in the Newtonian 5-body problem](https://arxiv.org/pdf/2610.32751)
