# Only finitely many angles occur in central configurations with given masses

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [097-only-finitely-many-angles-occur-in-central-configurations-wi-try1.lean](097-only-finitely-many-angles-occur-in-central-configurations-wi-try1.lean)

## Result
Fix any number of bodies n and any positive masses. Take every planar central configuration x for those masses and every triple of bodies (i, j, k), and collect the angles ∠(x_i, x_j, x_k). This set of real numbers is finite. So once the masses are fixed, the bodies of a central configuration can only meet at angles from a fixed finite list.

## How it follows from the hypothesis
1. Apply the hypothesis to n and m. It gives a finite set S of configurations such that every central configuration x is similar to some y in S. That means x_i = a·R(y_i) + b, where a ≠ 0, R is a linear isometry and b is a vector.
2. Translations cancel in differences: x_i - x_j = a·R(y_i) + b - (a·R(y_j) + b) = a·R(y_i - y_j).
3. Multiplying both vectors by the same nonzero scalar does not change the angle between them (`InnerProductGeometry.angle_smul_smul`). Applying a linear isometry does not change it either (`LinearIsometry.angle_map`, applied to `R` viewed as a linear isometry). So ∠(x_i, x_j, x_k) = ∠(y_i, y_j, y_k).
4. So every angle that occurs lies in the union, over y in S, of the angles of y over all triples (i, j, k). Each set in this union is the range of a function on the finite type Fin n × Fin n × Fin n, so it is finite. A finite union of finite sets is finite, and the set of angles is a subset of this union.

## Why the hypothesis is needed
The central configurations of a fixed list of masses are the solutions of a system of algebraic equations. Ruling out a positive-dimensional family of solutions takes real work. Such a family would move through different shapes and sweep out a whole interval of angles. So finiteness of the angle set is a nontrivial claim about the n-body equations, for every n and every choice of positive masses, and current methods cannot reach it. The argument above gets it directly from finiteness of similarity classes, because similarities preserve angles. Without the hypothesis, there is no finite list of model shapes for the angles to come from.

```lean
/-- For each `n` and positive masses, the set of all angles `∠ (x i) (x j) (x k)`
occurring among the bodies of planar central configurations is finite. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {θ : ℝ | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧
      ∃ i j k : Fin n, θ = EuclideanGeometry.angle (x i) (x j) (x k)}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English text says what the Lean `Result` says: for each n and positive masses, the set of angles ∠(x_i, x_j, x_k) across all planar central configurations and all triples is finite. It claims nothing more. The degenerate triples (i=j or j=k) add one fixed angle, π/2 under Mathlib's convention for a zero vector, so finiteness is unaffected.
- **From the wild part.** The answer is NO because Result is just the Hypothesis restated, not a consequence of it.
  - **Hypothesis ⇒ Result is trivial.** Similarities preserve angles, so the finite set S yields a finite set of angles. The proof only rewrites the hypothesis and adds nothing.
  - **Result ⇒ Hypothesis also holds, by elementary geometry.** Suppose the angle set A is finite. Each configuration gives a function from triples (i,j,k) to A, and there are only finitely many such functions. Two injective planar configurations with the same angle at every triple are similar. Fix bodies 0 and 1 by translation, rotation and scaling. The angles at those two bodies then pin down every other body up to one reflection, and the angles at 0 and 1 to body 2 fix that sign for everyone. Reflections count as isometries in `SimilarConfig`. So each angle function gives at most one similarity class, and there are finitely many classes.
  - **Consequence.** Result is equivalent to Smale's 6th problem, not a corollary of it. It inherits the whole difficulty, and the proof does no work beyond relabelling. The submission's own "why the hypothesis is needed" section admits this: it says proving finiteness of angles is the same as ruling out continuous families of configurations, and ruling those out is the original problem.
- **Novelty.** I searched for "finiteness central configurations angles finitely many shapes Smale sixth problem equivalent formulation" and found no source that states the problem in terms of angles. That is because the angle version is an obvious rewording that is equivalent to the usual one, not a new idea. Known results only cover special cases: n=3, n=4 (Hampton–Moeckel), generic masses for n=5 (Albouy–Kaloshin), plus 2026 preprints that claim n=5 for all masses. None of them gives the statement for all n, so Result is as open as the Hypothesis.
- **Verdict.** Not worth keeping. It is a restatement that adds no information.

Sources:
- [Central configuration (Wikipedia)](https://en.wikipedia.org/wiki/Central_configuration)
- [Smale's 6th problem for generic masses (arXiv 2301.02305)](https://arxiv.org/html/2301.02305v2)
- [Smale's sixth problem for five bodies in the plane, formalized in Lean (arXiv 2610.13100)](https://arxiv.org/pdf/2610.13100)
- [Finiteness of planar CCs of five bodies for all positive masses (arXiv 2610.16107)](https://arxiv.org/pdf/2610.16107)
- [Finiteness of planar CCs of five bodies with positive masses (arXiv 2610.28168)](https://arxiv.org/pdf/2610.28168)
- [Hampton–Jensen, restricted problem](https://users-math.au.dk/jensen/papers/HamptonJensen-Restricted.pdf)
