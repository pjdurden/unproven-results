# If vacuum energy is positive everywhere, the potential keeps falling at every distance

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [018-if-vacuum-energy-is-positive-everywhere-the-potential-keeps-try3.lean](018-if-vacuum-energy-is-positive-everywhere-the-potential-keeps-try3.lean)

## Result
Suppose the scalar potential is strictly positive at every point of field space, so every vacuum energy is positive dark energy. Then:

1. **Lower energy at every distance.** Take any field value p and any distance R > 0. Some field value q exactly R away from p has V(q) < V(p). So the potential cannot rise or level off in any closed ball around any point. From any point there is a strictly lower point at every scale. Following these points gives a runaway direction along which the energy keeps falling.
2. **Lower than today's energy density.** Take any time t on the cosmological background and any R > 0. Some field value exactly R away from the current field value φ(t) has potential energy strictly below the current total energy density 3 Mpl² H(t)².

## How it follows from the hypothesis
1. V is C², so it is continuous. The closed ball of radius R around p in ℝⁿ is compact and nonempty, so V attains its minimum on that ball at some point q.
2. Suppose q were strictly inside the ball. Then the ball is a neighbourhood of q, and a minimum on a neighbourhood is a local minimum of V. Since V(q) > 0, q would be a metastable de Sitter vacuum, which the hypothesis forbids. So dist(q, p) = R.
3. Because q minimizes V on the ball, V(q) ≤ V(p). Suppose V(q) = V(p). Then the centre p would also minimize V on the ball. The ball is a neighbourhood of p, so p would be a positive local minimum, which is again forbidden. Hence V(q) < V(p).
4. For part 2, apply steps 1 to 3 with p = φ(t). The Friedmann constraint gives 3 Mpl² H(t)² = ½|φ'(t)|² + V(φ(t)) ≥ V(φ(t)). So V(q) < V(φ(t)) ≤ 3 Mpl² H(t)².

## Why the hypothesis is needed
Take one field with the constant potential V ≡ 3, Mpl = 1, the field at rest at 0, and H ≡ 1. The Klein–Gordon and Friedmann equations hold, and V is positive everywhere. But no point has strictly lower energy than any other, so the Result fails. This World is a flat positive plateau. Every point in it is a positive local minimum, which is exactly what the hypothesis rules out.

```lean
/-- If the potential is positive everywhere, then (1) from every field value `p`, at every
distance `R > 0`, there is a field value exactly `R` away with strictly lower energy, and
(2) at every time, at every distance `R > 0` from the current field value, there is a field
value whose potential lies strictly below the current energy density `3 Mpl² H²`. -/
def Result (w : World) : Prop :=
  (∀ x, 0 < w.V x) →
    (∀ (p : Fin w.n → ℝ) (R : ℝ), 0 < R →
        ∃ q : Fin w.n → ℝ, dist q p = R ∧ w.V q < w.V p) ∧
    (∀ (t R : ℝ), 0 < R →
        ∃ q : Fin w.n → ℝ, dist q (w.φ t) = R ∧ w.V q < 3 * w.Mpl ^ 2 * w.H t ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails because the English says more than Result.**
  - The English says "following these points gives a runaway direction along which the energy keeps falling." Result proves nothing like that. It says nothing about a path, a limit, or V going to any value. A potential can satisfy Result and still be bounded below by a positive number, for example V = 1 + e^{x₁}. Result only says the minimum of V on each closed ball sits on the sphere and is below the centre value.
  - The English headline, "the potential keeps falling at every distance," and the phrase "runaway direction" both suggest a dynamical runaway. That is not formalized.
  - Part 2, which compares against 3Mpl²H², adds nothing physical. It is part 1 plus the Friedmann inequality V(φ) ≤ 3Mpl²H², which holds because kinetic energy is non-negative.
- **FROM_WILD fails because the hypothesis is only used as its mathematical content.**
  - If V > 0 everywhere, the Lean hypothesis reduces to "V has no local minimum." Result is then a textbook compactness argument: a continuous function with no local minima attains its minimum on any closed ball only on the boundary, and strictly below the centre value.
  - It is a restatement of "no local minima" in ball and sphere language. None of the physics in the de Sitter conjecture is used: not the gradient bound |∇V| ≥ cV/Mpl, not quantum gravity. The Klein–Gordon equation is unused, and the Friedmann equation only enters through a trivial inequality.
  - The "why the hypothesis is needed" counterexample, a flat plateau, just shows that a constant function has local minima.
- **NOVELTY: KNOWN.**
  - The conjecture's literature already states that a positive potential must keep decreasing or run away, and that positive local minima are excluded.
  - The original OOSV paper states this: [1806.08362](https://pdf.arxiv.org/pdf/1806.08362).
  - Lecture notes say the potential must decay exponentially at large field distances: [2212.06187](https://arxiv.org/pdf/2212.06187).
  - The refined conjecture, which forbids exactly positive minima, is in [1811.08889](https://arxiv.org/pdf/1811.08889) and [1904.05357](https://arxiv.org/pdf/1904.05357). The review [1903.06239](https://arxiv.org/pdf/1903.06239) covers the same ground.
  - The ball-minimum lemma itself is standard real analysis.
- **Verdict: not worth keeping.** It is a weaker, purely topological shadow of the conjecture, and the English oversells it as a runaway.
