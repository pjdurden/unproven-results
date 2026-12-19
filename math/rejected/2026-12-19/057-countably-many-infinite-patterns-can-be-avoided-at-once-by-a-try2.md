# Countably many infinite patterns can be avoided at once by a subset of [0,1] of almost full measure

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [057-countably-many-infinite-patterns-can-be-avoided-at-once-by-a-try2.lean](057-countably-many-infinite-patterns-can-be-avoided-at-once-by-a-try2.lean)

## Result
Take any sequence A_0, A_1, A_2, ... of infinite sets of reals and any ε > 0. Then there is a Lebesgue measurable set E ⊆ [0,1] with vol([0,1] \ E) < ε, so E leaves out less than ε of [0,1]. For every n, every x and every t ≠ 0, E does not contain the affine copy x + tA_n.

So a single set covering almost all of [0,1] avoids every affine copy of every pattern in a countable family. The hypothesis only gives, for one pattern at a time, a set of positive measure, and that measure may be tiny.

## How it follows from the hypothesis
1. Fix one infinite set A. The hypothesis gives a null-measurable set E_0 of positive measure that contains no copy x + tA. Replace E_0 by a measurable subset E that equals it almost everywhere. E has the same positive measure. It still avoids every copy because it is a subset of E_0.
2. Apply the Besicovitch form of the Lebesgue density theorem to the complement of E. For almost every x, the ratio vol(Eᶜ ∩ B(x,r)) / vol(B(x,r)) tends to the indicator of Eᶜ at x as r tends to 0 from above. Since E has positive measure, some point x of E has this property. At that x the limit is 0.
3. Given δ > 0, choose r > 0 with vol(Eᶜ ∩ [x-r, x+r]) < δ · 2r.
4. Rescale by g(u) = (x - r) + 2r u, which maps [0,1] onto [x-r, x+r]. Set F = [0,1] ∩ g⁻¹(E). Then [0,1] \ F ⊆ g⁻¹(Eᶜ ∩ [x-r, x+r]). Translation keeps measure, and pulling back under u ↦ 2r u multiplies measure by (2r)⁻¹. So vol([0,1] \ F) ≤ (2r)⁻¹ · δ · 2r = δ.
5. F avoids every affine copy of A. If x' + tA ⊆ F, then (x - r + 2r x') + (2r t)A ⊆ E with 2r t ≠ 0, which contradicts step 1.
6. Given a sequence A_n and ε > 0, choose positive δ_n with ∑ δ_n < ε. Build F_n as in steps 1 to 5 with vol([0,1] \ F_n) ≤ δ_n, and let E = ⋂ F_n. Then [0,1] \ E is the union of the sets [0,1] \ F_n, so its measure is at most ∑ δ_n < ε. E lies inside each F_n, so it avoids every copy of every A_n.

## Why the hypothesis is needed
Take the constant family A_n = A and ε = 1. The Result then gives a measurable set of positive measure with no affine copy of A. That is the conjecture for A, which is open. Unbounded sets A are easy to avoid. Bounded infinite sets, such as fast decreasing sequences, are not. So the Result cannot be proved without the conjecture's content.

The hypothesis does not control how large the avoiding set is, and it handles one pattern at a time. The density argument and the countable intersection turn that into almost full measure for countably many patterns at once.

```lean
/-- Simultaneous near-full avoidance: for any sequence of infinite sets of reals and any
`ε > 0`, some measurable `E ⊆ [0,1]` misses less than `ε` of `[0,1]` and contains no affine
copy `x + t A n` with `t ≠ 0`, for every `n`. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ n, (A n).Infinite) → ∀ ε : ℝ, 0 < ε →
    ∃ E ⊆ Set.Icc (0:ℝ) 1, MeasurableSet E ∧
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0:ℝ) 1 \ E) < ENNReal.ofReal ε ∧
      ∀ n, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t (A n) ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as the Lean `Result`: one measurable E ⊆ [0,1] that misses less than ε of [0,1] and contains no copy x + tAₙ with t ≠ 0, for every n. Nothing is added or dropped.
- **Why FROM_WILD is NO.** The Result is the hypothesis plus routine bookkeeping, not a new consequence. Taking every Aₙ equal to one A gives back the hypothesis, as the write-up itself says. In the other direction, two standard steps do all the work. First, the Lebesgue density theorem plus rescaling turns "positive measure" into "almost all of [0,1]". Second, intersecting countably many such sets, with their errors adding up to less than ε, handles the countable family. That intersection step is trivial because avoiding copies is preserved when you pass to a subset. So the Result is an equivalent restatement of the conjecture. The wild part is used once, for each Aₙ separately, and no new idea is combined with it.
- **Novelty.** Turning a positive-measure avoiding set into one of almost full measure by the density theorem is standard in the Erdős similarity literature. The 2412.11062 survey treats density-point and full-measure versions (non-universality "among sets with full upper density", "full-measure universal"). Kolountzakis already gets measure arbitrarily close to 1 in [0,1] with no hypothesis, though in a weaker almost-every-t form. I found no paper that states the countable-family version on its own, but it is a two-line folklore corollary. Calling it KNOWN in substance is fair.
- **Verdict:** not worth keeping.

Searches: "Erdős similarity problem non-universal set equivalent measure close to full Lebesgue density countable family avoid".

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/html/2412.11062v2)
- [On the Erdős similarity problem (arXiv 1512.05607)](https://arxiv.org/pdf/1512.05607)
- [Sets of full measure avoiding Cantor sets (arXiv 2209.10823)](https://arxiv.org/pdf/2209.10823)
- [Erdős similarity conjecture for two-fold sumsets with a geometric summand (arXiv 2607.03584)](https://arxiv.org/pdf/2607.03584)
- [Erdős similarity conjecture and Rajchman measures (arXiv 2609.04456)](https://arxiv.org/pdf/2609.04456)
