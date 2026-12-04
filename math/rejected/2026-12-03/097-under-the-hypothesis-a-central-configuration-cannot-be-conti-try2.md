# Under the hypothesis, a central configuration cannot be continuously deformed except by rescaling

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [097-under-the-hypothesis-a-central-configuration-cannot-be-conti-try2.lean](097-under-the-hypothesis-a-central-configuration-cannot-be-conti-try2.lean)

## Result
Fix any positive masses. Suppose a family of planar configurations x(t), t ∈ ℝ, depends continuously on t and every x(t) is a central configuration for those masses. Then any two members x(s) and x(t) differ only by a uniform rescaling of all mutual distances: there is one c > 0 with ‖x_t(i) − x_t(j)‖ = c · ‖x_s(i) − x_s(j)‖ for every pair of bodies i, j.

So for positive masses, no central configuration has a nontrivial continuous deformation. The only continuous motions through central configurations keep every distance ratio fixed. Rotations, reflections, translations and dilations are such motions.

## How it follows from the hypothesis
1. A similarity y ↦ a·R(y) + b multiplies every mutual distance by |a|, because x_i − x_j = a·R(y_i − y_j) and R is an isometry (`norm_sub_of_similar`).
2. So every distance ratio ‖x_i − x_j‖ / ‖x_k − x_l‖ is a similarity invariant, since the factor |a| ≠ 0 cancels (`ratio_eq_of_similar`).
3. The hypothesis gives a finite set S of representatives. Fix bodies k ≠ l. For any i and j, the function u ↦ ‖x_u(i) − x_u(j)‖ / ‖x_u(k) − x_u(l)‖ only takes values in a finite set: the same ratio applied to the members of S. This uses step 2 and the fact that each x(u) is similar to some member of S.
4. That function is continuous in u. The denominator never vanishes because every central configuration is injective, so x_u(k) ≠ x_u(l).
5. A continuous real function on ℝ that takes only finitely many values is constant. If it took two different values, the intermediate value theorem would make it hit every point of the interval between them, and that interval is infinite (`const_of_finite_range`). So every distance ratio is the same at s and at t (`ratio_const`).
6. Take c = ‖x_t(k) − x_t(l)‖ / ‖x_s(k) − x_s(l)‖, which is positive. Equal ratios then give ‖x_t(i) − x_t(j)‖ = c·‖x_s(i) − x_s(j)‖ for all i and j. If there are no two distinct bodies, every distance is 0 and c = 1 works.

## Why the hypothesis is needed
The conclusion says that for positive masses, central configurations admit no continuous family of distinct shapes. Proving this is open in general. A continuum of non-similar shapes would contradict it, and the only thing in this argument that rules such a continuum out is the finiteness in the hypothesis. Positivity of the masses matters: with one negative mass, Roberts found a continuous family of non-similar five-body central configurations, which is exactly the kind of family this result forbids. Without the hypothesis, nothing ties the continuous parameter t to a discrete set of values. The finiteness of similarity classes is what turns continuity into constancy of shape.

```lean
/-- For any positive masses, every continuous one-parameter family of planar central
configurations moves only by a uniform rescaling of all mutual distances: any two
members of the family have all their mutual distances in one common positive ratio. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ x : ℝ → (Fin n → Plane), Continuous x →
      (∀ t, IsCentralConfiguration m (x t)) →
        ∀ s t : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ i j : Fin n, ‖x t i - x t j‖ = c * ‖x s i - x s j‖
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English "Result" section says what the Lean `Result` says. Both fix positive masses and a continuous family x : ℝ → configurations in which every member is a central configuration. For any s and t, both give one c > 0 with ‖x_t i − x_t j‖ = c·‖x_s i − x_s j‖ for all i, j. There are two small wording problems, neither of which changes the claim. The headline "cannot be continuously deformed except by rescaling" leaves out rotations and translations, which the distance-ratio statement does allow. The text also counts reflections as "continuous motions," which they are not. Neither makes the English claim stronger than the Lean.
- **FROM_WILD: NO.** The hypothesis is used in a trivial way, and the Result is essentially a restatement of it.
  - The proof is the standard argument that a continuous function on a connected space with finitely many values is constant. It is applied to distance ratios, which don't change under similarity. Finiteness turns directly into "no continuum" without any real use of the hypothesis's content.
  - The two statements are close to equivalent. Central configurations modulo similarity form a real semialgebraic set, and a semialgebraic set has finitely many connected components. So it is infinite exactly when it contains a non-constant continuous arc. That means "finitely many classes" and "no continuous family of non-similar central configurations" are the same statement, up to standard real algebraic geometry. The finiteness literature works this way: Albouy–Kaloshin assume infinitely many configurations, follow a "continuum" of them into the complex domain, and study its singular sequences. Roberts' negative-mass continuum is cited because it is a counterexample to finiteness, which shows the community already treats a continuum as the same as failure of finiteness.
  - So the Result is a well-known reformulation, or a slightly weaker form, of the hypothesis. It is not a new consequence of the "wild" part.
- **NOVELTY: KNOWN.** That finiteness of central configurations rules out any continuous family of them is folklore in the Smale-6 literature. The Hampton–Moeckel and Albouy–Kaloshin approach is built on studying a hypothetical continuum. I didn't find this exact Lean statement anywhere, but its mathematical content is well known.
- **Search:** "central configurations finiteness equivalent no continuum algebraic Albouy Kaloshin".
- **Verdict:** Not worth keeping. It is a near-tautological weakening of the hypothesis, proved by "discrete plus connected implies constant."

Sources:
- [Albouy–Kaloshin, Finiteness of central configurations of five bodies in the plane (Annals 2012)](https://annals.math.princeton.edu/2012/176-1/p10)
- [Yu–Zhu, On the finiteness of four-body central configurations](https://arxiv.org/pdf/2103.08906)
- [Chang–Chen, Toward finiteness of CCs for the planar six-body problem](https://arxiv.org/pdf/2303.02853)
- [Finiteness in several exceptional cases of five bodies](https://arxiv.org/pdf/2601.01165)
- [Smale's sixth problem for five bodies, formalized in Lean](https://arxiv.org/pdf/2610.13100)
- [Finiteness of planar CCs of five bodies with positive masses](https://arxiv.org/pdf/2610.28168)
