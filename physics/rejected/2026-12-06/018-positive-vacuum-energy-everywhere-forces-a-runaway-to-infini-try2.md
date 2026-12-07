# Positive vacuum energy everywhere forces a runaway to infinite field distance

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [018-positive-vacuum-energy-everywhere-forces-a-runaway-to-infini-try2.lean](018-positive-vacuum-energy-everywhere-forces-a-runaway-to-infini-try2.lean)

## Result
Suppose the potential is strictly positive everywhere in field space, so the vacuum energy is never zero or negative. Then for every field value p and every radius R there is a field value q farther than R from p whose energy is strictly lower than the energy at every point of the closed ball of radius R around p.

So the potential never reaches its infimum. Every ball, however large, has a lower-energy point outside it, and the lowest energies are approached only at infinite distance in field space. This is runaway behaviour of the Dine–Seiberg type, which underlies rolling quintessence. A scalar field that loses energy can never come to rest in a bounded region of moduli space. Its only possible destination is the asymptotic boundary.

## How it follows from the hypothesis
1. If R < 0, the ball is empty. Take q = p, because dist p p = 0 > R.
2. If R ≥ 0, the closed ball K of radius R around p is nonempty. It is also compact, because finite-dimensional field space is proper. V is C², so it is continuous, and it attains its minimum over K at some point x.
3. Some point q has V(q) < V(x). Suppose there were none. Then V(x) ≤ V everywhere, so x is a global minimum and therefore a local minimum. Since V(x) > 0, x would be a metastable de Sitter vacuum, which the hypothesis rules out.
4. That q cannot lie in K, because V(x) is the minimum over K. So dist q p > R.
5. For every y in K, V(q) < V(x) ≤ V(y).

## Why the hypothesis is needed
Take one scalar field with V(φ) = 3 + φ², Mpl = 1, and the static solution φ ≡ 0, H ≡ 1. The Klein–Gordon equation holds because V'(0) = 0. The Friedmann constraint holds because 3·1·1 = 0 + 3. V is positive everywhere, but φ = 0 is a stable de Sitter vacuum. With p = 0 and R = 0, a valid q would need 3 + q² < 3, which is impossible. So Result fails in this world.

```lean
/-- Runaway principle: if the vacuum energy is positive everywhere in field space, then
outside every closed ball there is a field value with lower energy than every point
inside the ball, so the infimum is approached only at infinite field distance. -/
def Result (w : World) : Prop :=
  (∀ q, 0 < w.V q) →
    ∀ (p : Fin w.n → ℝ) (R : ℝ), ∃ q, R < dist q p ∧
      ∀ x ∈ Metric.closedBall p R, w.V q < w.V x
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH**
- The core English sentence ("for every p and R there is q with dist q p > R and V(q) below every point of the closed ball") matches Result.
- The prose then claims more than Result says. "A scalar field that loses energy can never come to rest in a bounded region" and "its only possible destination is the asymptotic boundary" are claims about dynamics. Result says nothing about trajectories, and it ignores the World's φ, H, KG and Friedmann fields entirely.
- That dynamical claim is also false under the hypothesis. The hypothesis only rules out positive local minima. A field can still sit forever at a critical point with V > 0 that is a saddle or a maximum (an unstable dS point is still a static KG solution). A field can also slow down and settle while still in a finite region.
- "Underlies rolling quintessence" is interpretation, not part of the theorem.

**FROM_WILD**
- In the proof, the hypothesis is used only to say "V has no positive global minimum." Combined with V > 0 everywhere, that just means "V never attains its infimum."
- From there, Result follows from the extreme value theorem on a compact ball in ℝⁿ. Result is essentially a restatement of "inf not attained" in ball language.
- The quantum-gravity content of the conjecture is never used. Neither are the slope bound |∇V| ≥ cV/Mpl or any of the cosmology fields. The proof would work for any continuous positive function on ℝⁿ with no global minimum.
- The counterexample (V = 3 + φ²) only shows that Result needs *some* hypothesis forbidding a global minimum. It does not show that it needs the wild part.

**NOVELTY**
- That positive potentials in quantum gravity must run off to infinite field distance is the standard reading of the dS/asymptotic dS conjecture. It is explicitly framed in the literature as a generalized Dine–Seiberg runaway.
- The mathematical step itself is textbook real analysis.

Searches: one query for "de Sitter swampland conjecture positive potential runaway infinite field distance Dine-Seiberg". Relevant hits:
- [Lectures on the Swampland Program (2102.01111)](https://arxiv.org/pdf/2102.01111): positive potentials run toward infinite-distance points, described as a generalization of the Dine–Seiberg problem.
- [Junghans (1811.06990)](https://arxiv.org/pdf/1811.06990): Dine–Seiberg-type runaway, and how flux can avoid it.
- [Bounds on Slow Roll at the Boundary of the Landscape (1810.09406)](https://arxiv.org/pdf/1810.09406): frames swampland bounds as a kind of Dine–Seiberg argument.
- [Distance and de Sitter Conjectures on the Swampland (1810.05506)](https://arxiv.org/pdf/1810.05506): Ooguri–Palti–Shiu–Vafa, linking the distance and dS conjectures.

Verdict: not worth keeping. The result is trivial analysis wrapped in physics language, and the English oversells it with a dynamical claim that is false.
