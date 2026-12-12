# Every potential well enclosed by a barrier must reach zero or negative vacuum energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [018-every-potential-well-enclosed-by-a-barrier-must-reach-zero-o-try1.lean](018-every-potential-well-enclosed-by-a-barrier-must-reach-zero-o-try1.lean)

## Result
Take a closed ball of radius r > 0 around a point p in field space. Suppose the potential at p is strictly lower than at every point of the boundary sphere, so the ball is a basin walled in by a barrier. Then some point strictly inside the ball has zero or negative potential, which is a Minkowski or anti-de Sitter point.

So a false vacuum with positive energy can never be trapped. If the potential is strictly positive everywhere inside a basin closed off by a barrier, the barrier condition cannot hold. The result holds for any number of moduli. It does not assume that V is bounded or has any particular shape.

## How it follows from the hypothesis
1. V has continuous second derivatives, so it is continuous. Field space has finite dimension, so the closed ball is compact. By the extreme value theorem, V on the closed ball reaches its minimum at some point x.
2. The minimum point x cannot lie on the boundary sphere. If it did, the barrier condition would give V(p) < V(x), while minimality gives V(x) ≤ V(p). So x is in the open ball.
3. Since x is in the open ball, the closed ball is a neighbourhood of x. A minimum over a neighbourhood is a local minimum, so x is a local minimum of V on the whole field space.
4. The hypothesis says no local minimum has positive energy. So V(x) ≤ 0, and x is the interior point we need.

## Why the hypothesis is needed
Take one scalar field with V(φ) = 3 + φ² and Mpl = 1, and the static background φ ≡ 0 with H ≡ 1.
- The Klein-Gordon equation holds because ∇V(0) = 0, as at any local minimum.
- The Friedmann constraint reads 3 = 0 + V(0), which holds.
- Take p = 0 and r = 1. On the boundary sphere V = 4, which is more than V(0) = 3, so the barrier condition holds.
- But V ≥ 3 everywhere, so no interior point has V ≤ 0, and the Result fails.

This world is exactly the metastable de Sitter vacuum that the conjecture rules out.

```lean
/-- A barrier-enclosed basin of the potential (the value at the centre `p` is strictly
below every value on the sphere of radius `r`) always contains, strictly inside, a point
of non-positive vacuum energy. -/
def Result (w : World) : Prop :=
  ∀ (p : Fin w.n → ℝ) (r : ℝ), 0 < r →
    (∀ q, dist q p = r → w.V p < w.V q) →
    ∃ x, dist x p < r ∧ w.V x ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says what `Result` says. Take a ball around p whose centre value is strictly below every value on the boundary sphere; then some interior point has V ≤ 0. One small point: `dist` on `Fin n → ℝ` is the sup metric, so the "ball" and "sphere" are really a cube and its surface, not Euclidean ones. The argument works the same way, so this doesn't change the claim. The extra sentences ("a positive false vacuum can never be trapped", "no boundedness assumed") are fair readings of it. The counterexample V = 3 + φ² is a real model of the World fields. The n = 0 case is consistent with the hypothesis.
- **FROM_WILD:** This is a near-restatement of the hypothesis. The only extra input is textbook analysis: a continuous function on a compact set reaches a minimum (extreme value theorem), a barrier pushes that minimum into the interior, and an interior minimum is a local minimum. Applying the hypothesis then gives V ≤ 0. So the Result is just the hypothesis "no local minimum with V > 0", passed through one compactness step, and slightly weakened: it says nothing about flat or non-strict local minima. Nothing from the dynamics (the Klein–Gordon and Friedmann fields) is used, and nothing beyond the conjecture's literal definition. "A trapped false vacuum would contain a local minimum" is exactly why the dS conjecture is stated in terms of local minima in the first place.
- **NOVELTY:** I searched for "de Sitter swampland conjecture no local minimum positive potential barrier basin implies AdS or Minkowski point". Nothing states this exact lemma, but the content is the standard reading of the conjecture: no stable or metastable minimum with V > 0 (OOSV 1806.08362; reviews 1903.06239, 2212.06187). Turning "basin with a barrier" into "local minimum" is the usual compactness fact. I'm treating it as KNOWN mathematics wrapped around a known conjecture.
- **Verdict:** Don't keep it. It's a decorative corollary of the hypothesis by way of the extreme value theorem, with no new physics.

Sources:
- [Obied–Ooguri–Spodyneiko–Vafa, arXiv:1806.08362](https://pdf.arxiv.org/pdf/1806.08362)
- [The Swampland: Introduction and Review, arXiv:1903.06239](https://arxiv.org/pdf/1903.06239)
- [Lectures on the string landscape and the Swampland, arXiv:2212.06187](https://arxiv.org/pdf/2212.06187)
- [Further refining the de Sitter swampland conjecture, arXiv:1811.08889](https://arxiv.org/pdf/1811.08889)
- [From Swampland to Phenomenology and Back, arXiv:1904.05357](https://arxiv.org/pdf/1904.05357)
