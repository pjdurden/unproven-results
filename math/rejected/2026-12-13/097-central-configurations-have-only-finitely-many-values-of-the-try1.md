# Central configurations have only finitely many values of the normalized energy U²·J

- Hypothesis: #97 Finiteness of central configurations ([file](../../hypotheses/097-finiteness-of-central-configurations.md), [Lean](../../formal/H097.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [097-central-configurations-have-only-finitely-many-values-of-the-try1.lean](097-central-configurations-have-only-finitely-many-values-of-the-try1.lean)

## Result
Fix any number of bodies n and any positive masses m. Define two quantities for a configuration x:
- the Newtonian potential U(x) = Σ_{i,j} m_i m_j / |x_i − x_j|
- the mutual moment of inertia J(x) = Σ_{i,j} m_i m_j |x_i − x_j|²

Both sums run over ordered pairs, and the diagonal terms are 0. Then the quantity U(x)²·J(x) takes only finitely many values as x ranges over all planar central configurations for m.

U²J is the squared normalized potential, U·√J, read on the shape sphere. Central configurations are the critical points of this function. So the Result says that, for every list of masses, the relative equilibria come in only finitely many energy levels.

## How it follows from the hypothesis
1. (`sim_dist`) Suppose x = a·R(y) + b, with a ≠ 0 and R a linear isometry. Then x_i − x_j = a·R(y_i − y_j). So every mutual distance of x equals |a| times the matching distance of y, and |a| ≠ 0.
2. (`invariance`) Write s = |a|. Each term of U is divided by s, so U(x) = U(y)/s. Each term of J is multiplied by s², so J(x) = s²·J(y). The factors cancel in U²J, so U(x)²J(x) = U(y)²J(y). Similar configurations therefore have the same normalized energy. Division by a zero distance gives 0 on both sides, so the identity holds term by term with no case split.
3. (`main`) For given positive masses, the Hypothesis gives a finite set S such that every central configuration is similar to some y in S. By step 2, the energy of each central configuration equals the energy of a member of S. So the set of values lies inside the image of S under U²J. The image of a finite set is finite.

## Why the hypothesis is needed
The Result bounds the energy levels of all central configurations, for every n and every choice of positive masses. Proving it in general needs control over the whole solution set of the central configuration equations. Without the Hypothesis, the only known route is a real-algebraic one: the semialgebraic Sard theorem says a semialgebraic function has finitely many critical values. That theory is not in Mathlib. Nothing elementary rules out a continuum of central configurations sweeping through a range of energies. The Hypothesis supplies the finite set of shapes, and similarity invariance turns that into finitely many energy values.

```lean
/-- Newtonian potential (ordered pairs, diagonal terms vanish). -/
def potential {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j, m i * m j / ‖x i - x j‖

/-- Mutual moment of inertia (ordered pairs). -/
def inertiaPairs {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j, m i * m j * ‖x i - x j‖ ^ 2

/-- Scale invariant normalized energy `U^2 * J`. -/
def shapeEnergy {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  potential m x ^ 2 * inertiaPairs m x

def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {v : ℝ | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧ v = shapeEnergy m x}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English says that U²J takes only finitely many values over planar central configurations, for every n and every choice of positive masses. That is exactly what Result says. Both sides use ordered pairs, both use the convention that a zero distance gives a zero term, and both use the same IsCentralConfiguration. The extra remarks ("critical points of U√J on the shape sphere", "finitely many energy levels") are commentary and do not add to the formal claim. One thing a hostile reader might notice: the Lean definition of a central configuration lets `lam` have any sign, and for n ≤ 1 it holds vacuously. Neither point changes the match.

**From the wild part: no, for two separate reasons.**
1. **The hypothesis is only used decoratively.** The derivation is three lines. U²J is unchanged by similarity, so its values lie in the image of the finite set S, and the image of a finite set is finite. The Result is just a coarsening of the Hypothesis: a function that is constant on similarity classes, pushed forward through the finiteness statement. It adds no new content beyond what the Hypothesis already gives.
2. **The Result is known to be true without the hypothesis.**
   - In any fixed dimension, the central configuration equations define a semialgebraic set.
   - Central configurations are exactly the critical points of U restricted to I = const, or equivalently of the homogeneous function U²J. Both are semialgebraic.
   - The semialgebraic Sard theorem (Bochnak–Coste–Roy; also o-minimal Sard) says a semialgebraic C¹ function has finitely many critical values.
   - So the set of values of U²J over central configurations is finite, for every n and all masses. This uses known mathematics and none of Smale's sixth problem.
   
   The proof's own section "Why the hypothesis is needed" admits this route exists. It only argues that the route is not in Mathlib. A missing library lemma does not make the result depend on the open conjecture. Wild-looking content of this kind, finitely many critical values but possibly a continuum of critical points, is exactly the gap that makes Smale's sixth problem hard. The Result sits on the easy side of that gap.

**Novelty.**
- I ran one web search on central configurations, finitely many critical values, the normalized potential and semialgebraic Sard.
- The background it confirms: Hampton–Moeckel proved finiteness for n=4 and Albouy–Kaloshin for planar n=5; generic finiteness is known (arXiv 1508.06593); finiteness modulo similarity is open in general (arXiv 1406.6887); arXiv 1406.6887 also counts critical values of the normalized potential for collinear configurations; recent five-body work is arXiv 2610.28168.
- No search result states the general critical-value claim word for word. I'm calling it KNOWN because it follows directly from a textbook theorem (semialgebraic Sard applied to an algebraic variational problem), not because I found a paper that states it.

**Verdict:** not worth keeping. It is a trivial corollary of the Hypothesis, and it is already true without it.

Sources:
- [arXiv 1406.6887 – Generic uniqueness of the minimal Moulton central configuration](https://ar5iv.arxiv.org/html/1406.6887)
- [arXiv 1508.06593 – New equations for central configurations and generic finiteness](https://arxiv.org/pdf/1508.06593)
- [arXiv 2610.28168 – Finiteness of planar central configurations of five bodies](https://arxiv.org/pdf/2610.28168)
- [arXiv 2502.20228 – Finiteness of non-degenerate central configurations, homogeneous potential](https://arxiv.org/pdf/2502.20228)
- [Wikipedia – Central configuration](https://en.wikipedia.org/wiki/Central_configuration)
