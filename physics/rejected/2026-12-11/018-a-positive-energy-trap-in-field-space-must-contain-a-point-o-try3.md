# A positive-energy trap in field space must contain a point of non-positive vacuum energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [018-a-positive-energy-trap-in-field-space-must-contain-a-point-o-try3.lean](018-a-positive-energy-trap-in-field-space-must-contain-a-point-o-try3.lean)

## Result

Suppose the potential has a "trapping well": some point p of field space lies strictly below every point on the boundary of a box of radius r > 0 around it. The box uses the sup-norm, so it is a cube. Then somewhere inside that box the potential takes a value V ≤ 0, which is Minkowski or AdS energy.

Here is what that means physically. If a scalar potential has walls that rise on every side of some region, the region cannot be filled only with positive vacuum energy. However high the walls are, and however positive V is at the bottom of the region you can see, V must drop to zero or below somewhere inside. A false vacuum with positive energy surrounded by barriers in every field direction is ruled out.

This is a global statement about the potential over a whole region. The hypothesis is pointwise and only says something about local minima. The Result never mentions minima. Its assumption is strict, on the boundary only, and does not assume any critical point exists.

## How it follows from the hypothesis

1. V is C², so it is continuous. The closed box K = closedBall(p, r) in the finite-dimensional space ℝⁿ is compact and contains p.
2. By the extreme value theorem, V restricted to K reaches its minimum at some point q in K.
3. q is in K, so it satisfies the distance bound. Now suppose V(q) > 0, aiming for a contradiction.
4. q cannot be on the boundary. If dist(q, p) = r, the wall assumption gives V(p) < V(q). But q minimizes V over K and p is in K, so V(q) ≤ V(p). That is a contradiction. So dist(q, p) < r.
5. Then the open ball around p is a neighbourhood of q and sits inside K. So K is a neighbourhood of q, and the minimum over K is a local minimum of V on all of field space.
6. That makes q a local minimum with V(q) > 0, which is a metastable de Sitter vacuum. The hypothesis forbids this. So V(q) ≤ 0.

## Why the hypothesis is needed

Take the world with no fields and constant potential V = 3, with Mpl = 1 and H = 1. The Friedmann constraint 3·1·1 = 0 + 3 holds. Field space is a single point, so the boundary of a box of radius 1 is empty and the wall condition holds vacuously. But V = 3 > 0 everywhere, so there is no point with V ≤ 0. Result fails. This is a pure de Sitter vacuum, exactly what the conjecture forbids.

The converse does not hold either, so Result is not a rephrasing of the hypothesis. A positive constant potential in one field satisfies Result vacuously, because no point is strictly below a surrounding wall. Yet every point of it is a positive-energy local minimum.

```lean
/-- A positive-energy trap is impossible: if a field-space point lies strictly below the
entire boundary of a (sup-norm) box around it, then somewhere in the box the vacuum energy
is non-positive (Minkowski or AdS). -/
def Result (w : World) : Prop :=
  ∀ (p : Fin w.n → ℝ) (r : ℝ), 0 < r →
    (∀ q : Fin w.n → ℝ, dist q p = r → w.V p < w.V q) →
    ∃ q : Fin w.n → ℝ, dist q p ≤ r ∧ w.V q ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what Result says. In Mathlib, `dist` on `Fin n → ℝ` is the sup-norm, so "box/cube" is correct. The hypothesis is strict, on the boundary only, and the conclusion is some point with V ≤ 0 in the closed ball. Two phrases are loose: "barriers in every field direction" (the Lean condition is the whole sup-sphere) and calling V(q) ≤ 0 "Minkowski or AdS energy" (q need not be a vacuum). Neither changes the mathematical claim.
- **FROM_WILD.** The answer is NO for these reasons:
  - **The hypothesis is only plugged in.** Result is "no positive-V local minimum" chained with a textbook lemma. The lemma says: a continuous function on a compact ball that is strictly lower at the centre than on the whole boundary sphere reaches its minimum inside the ball, and that point is a local minimum. The hypothesis is used once, applied to that point. All the real work is the extreme value theorem, which is known mathematics.
  - **It is a weaker restatement.** Result is just the hypothesis restricted to local minima that a compactness argument can detect. It is strictly weaker than the hypothesis, as the converse counterexample in the write-up admits. So it is a special case or weakening of the hypothesis, not a new consequence.
  - **The cosmology is never used.** Nothing about rolling, the time dependence of dark energy, the Klein–Gordon equations, the Friedmann constraint, Mpl, H or φ(t) appears in the argument.
  - **The physics claim is circular.** "A positive-energy trap is impossible" assumes what the conjecture already forbids: a positive false vacuum.
  - **The "needed" counterexample is degenerate.** With n = 0 the boundary sphere is empty, so that check only shows the hypothesis is not redundant in a trivial case.
- **NOVELTY.** That a strict boundary minimum on a compact ball gives an interior local minimum is standard analysis; it is the same compactness step used in mountain-pass and coercivity arguments. The swampland literature already states the conjecture as forbidding positive local minima. It also notes the refined variants that allow positive maxima and false vacua when an AdS vacuum exists (Park). One search found no separate statement of "trap ⇒ V ≤ 0 inside", but it is an immediate corollary. Verdict: not worth keeping.

Sources:
- [Obied–Ooguri–Spodyneiko–Vafa, arXiv:1806.08362](https://arxiv.org/pdf/1806.08362v1)
- [Ooguri–Palti–Shiu–Vafa, refined dS conjecture, arXiv:1810.05506 context / Further refining, arXiv:1811.08889](https://arxiv.org/pdf/1811.08889)
- [The Swampland: Introduction and Review, arXiv:1903.06239](https://arxiv.org/pdf/1903.06239)
- [From Swampland to Phenomenology and Back, arXiv:1904.05357](https://arxiv.org/pdf/1904.05357)
- [Lectures on the string landscape and the Swampland, arXiv:2212.06187](https://arxiv.org/pdf/2212.06187)
- [Park, arXiv:1809.00478](https://pdf.arxiv.org/pdf/1809.00478)
- [Higgs near-criticality, arXiv:1902.04559](https://www.arxiv.org/pdf/1902.04559)
