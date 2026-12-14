# Assuming the conjecture, ×2,×3-ergodic measures with no mass on rational points are rotation invariant

- Hypothesis: #96 Furstenberg times 2 times 3 conjecture ([file](../../hypotheses/096-furstenberg-times-2-times-3-conjecture.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [096-assuming-the-conjecture-2-3-ergodic-measures-with-no-mass-on-try1.lean](096-assuming-the-conjecture-2-3-ergodic-measures-with-no-mass-on-try1.lean)

## Result
Let μ be a Borel probability measure on the circle ℝ/ℤ. Assume three things:
- μ is invariant under x ↦ 2x and under x ↦ 3x.
- μ is ergodic for the two maps acting together.
- μ gives zero mass to every rational point, meaning every x with q·x = 0 for some positive integer q.

Then μ is invariant under every rotation: μ(c + A) = μ(A) for every c and every measurable A.

So invariance under two multiplicative maps, together with having no atoms at rational points, forces invariance under the whole additive group.

## How it follows from the hypothesis
1. The hypothesis gives two cases: μ is Lebesgue measure, or μ is concentrated on a finite set F.
2. If μ is Lebesgue measure, it is Haar measure on the circle, so it is rotation invariant (`measure_preimage_add`).
3. In the finite case, F must contain a point x with μ{x} > 0. Otherwise μ(F) = 0, and together with μ(Fᶜ) = 0 this gives μ(circle) = 0, which contradicts μ(circle) = 1.
4. Doubling a point never lowers its mass: μ{y} ≤ μ{2y} (`atom_mono`). This holds because y lies in the preimage of {2y} under doubling and μ is ×2-invariant. By induction, μ{x} ≤ μ{2^k x} for every k (`atom_iter`).
5. So every point 2^k x has positive mass. Since μ(Fᶜ) = 0, each of these points lies in F.
6. Suppose 2^j x = 2^k x for some j < k. Then (2^k − 2^j)·x = 0 with 2^k − 2^j > 0 (`tors`), so x is a rational point and μ{x} = 0 by assumption. This contradicts step 3, so the map k ↦ 2^k x is injective.
7. An injective sequence cannot lie entirely inside the finite set F, so the finite case is impossible.

## Why the hypothesis is needed
Without the conjecture, nothing rules out an ergodic ×2,×3-invariant measure that is continuous and singular, such as a positive-dimensional fractal measure. Such a measure would meet every assumption of Result without being rotation invariant. Whether such measures exist is exactly the open part of Furstenberg's problem. The proof uses the conjecture's dichotomy, and the rest of the work shows that a finitely supported invariant measure would have to put an atom on a rational point.

```lean
open MeasureTheory

/-- If a ×2,×3-invariant, jointly ergodic probability measure on the circle gives no mass
to rational (finite additive order) points, then it is invariant under all rotations. -/
def Result : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (∀ x : UnitAddCircle, ∀ q : ℕ, 0 < q → q • x = 0 → μ {x} = 0) →
    ∀ (c : UnitAddCircle) (s : Set UnitAddCircle), MeasurableSet s →
      μ ((fun y => c + y) ⁻¹' s) = μ s
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches the Lean exactly. "Rational point" means some q > 0 has q·x = 0. The conclusion says μ(c + A) = μ(A) for every c and every measurable A, and the preimage of A under y ↦ c + y is (−c) + A, so the two agree. The claim adds nothing beyond the Lean statement.
- **From the wild part:** Result is the conjecture restated, not a consequence of it.
  - A rotation-invariant Borel probability measure on ℝ/ℤ is Haar measure, which is Lebesgue measure. So "rotation invariant" in the conclusion just means "μ = Lebesgue".
  - The "no mass at rational points" assumption only rules out the finite-support case. That is standard: a finite set invariant under ×2 must consist of rational points.
  - So Result says: an ergodic ×2,×3-invariant measure with no atoms at rational points is Lebesgue. That is the atomless form of Furstenberg's conjecture, which the literature already treats as equivalent to the ergodic form.
  - The proof's only real work is steps 3–7, which kill the finite case using the injective orbit 2^k·x. That is routine and doesn't touch the hard part of the conjecture. The hypothesis is used directly, with the Lebesgue case simply reworded as Haar invariance.
- **Novelty:** Tal's survey on the source arXiv paper states the atomless form directly (atomless + invariant under ×2 and ×3 ⇒ μ = λ). It also notes that adding ergodicity gives an equivalent conjecture via ergodic decomposition. This is textbook framing, and I found nothing new here.
- **Searches:** "Furstenberg ×2 ×3 conjecture non-atomic ergodic invariant measure must be Lebesgue equivalent formulation."
- **Verdict:** Not worth keeping. It restates the hypothesis in different words.

Sources:
- [Tal, Furstenberg's Times 2, Times 3 Conjecture (a Short Survey)](https://arxiv.org/pdf/2110.05989)
- [HTML version of the survey](https://arxiv.org/html/2110.05989v16)
- [Empirical approach to the ×2,×3 conjecture](https://arxiv.org/pdf/1901.01452)
- [Formulations of Furstenberg's ×2 ×3 conjecture in complex analysis and operator algebras](https://arxiv.org/pdf/2410.22701)
