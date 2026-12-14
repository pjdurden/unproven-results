# Conditionally, every infinite pattern is avoided by a set covering almost all of [0,1], and every copy has infinitely many points outside it

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [057-conditionally-every-infinite-pattern-is-avoided-by-a-set-cov-try2.lean](057-conditionally-every-infinite-pattern-is-avoided-by-a-set-cov-try2.lean)

## Result
Assume the Erdős similarity conjecture. Let A be any infinite set of reals and let ε > 0. Then there is a Borel set E ⊆ [0,1] such that:
- E misses less than ε of [0,1], meaning vol([0,1] \ E) < ε; and
- every nondegenerate affine copy x + tA (t ≠ 0) has infinitely many points outside E.

The hypothesis only gives some set of positive measure, which may be very thin. Each copy then only has to leave it at one point. Here the avoiding set fills almost all of an interval, and E must fail to contain every cofinite part of every copy, not just the copy itself.

## How it follows from the hypothesis
1. **Pick a sequence.** Choose an injective sequence g : ℕ → A. Each tail T_n = g({n, n+1, ...}) is an infinite set.
2. **Apply the hypothesis to each tail.** For each n, the hypothesis gives a null-measurable set E0_n of positive measure that contains no copy x + tT_n. Shrink E0_n to a Borel subset M_n with the same measure. M_n still avoids every copy of T_n.
3. **Rescale with Lebesgue density.** Mathlib's Besicovitch density theorem gives a point x of M_n where the density of M_n tends to 1. So there is a ball [x−r, x+r] in which the part outside M_n has measure less than δ·2r. Pull M_n back along the map u ↦ (x−r) + 2r·u. The pulled-back set misses less than δ of [0,1], and because the map is affine it still avoids every copy of T_n. Lemma `dense_rescale` does this, computing the measures with `Real.volume_preimage_mul_left` and translation invariance.
4. **Intersect countably many.** Pick positive δ_n with Σ δ_n < ε. Let E be [0,1] intersected with all the rescaled sets. Countable subadditivity gives vol([0,1] \ E) ≤ Σ δ_n < ε. E is Borel, and E avoids every copy of every tail T_n.
5. **Infinitely many points outside E.** Suppose (x + tA) \ E were finite for some t ≠ 0. Since k ↦ x + t·g(k) is injective, only finitely many k, all at most some N, would have x + t·g(k) outside E. Then the copy x + tT_{N+1} would lie in E, and so a + c·x + (c·t)·T_{N+1} would lie in E0_{N+1}, where u ↦ a + c·u is the step-3 rescaling for n = N+1. That contradicts step 2.
6. **Converse.** Taking ε = 1/2 forces vol E > 0, and an infinite set of points outside E rules out containment. So the Result implies the Hypothesis.

## Why the hypothesis is needed
The Result implies the conjecture directly (`reverse`): take ε = 1/2, and an infinite set of points outside E is in particular nonempty. So an unconditional proof of the Result would settle the Erdős similarity conjecture, which is open. The wild assumption is used in step 2, once for each tail T_n. Density, rescaling and the countable intersection then turn "some thin set avoids A" into "a set filling almost all of [0,1] avoids every cofinite part of every copy of A". The rejected result only combined finitely many sets. This one needs countably many sets, each rescaled through a density point so that their sizes add up correctly.

```lean
/-- For every infinite set `A` of reals and every `ε > 0`, there is a Borel set `E ⊆ [0,1]`
missing less than `ε` of `[0,1]`, such that every affine copy `x + t A` (`t ≠ 0`) has
infinitely many points outside `E`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite → ∀ ε : ℝ, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc 0 1 ∧
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0:ℝ) 1 \ E) < ENNReal.ofReal ε ∧
      ∀ x t : ℝ, t ≠ 0 → (affineCopy x t A \ E).Infinite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The English matches `Result` without overclaiming. It describes a Borel `E ⊆ [0,1]` with `vol([0,1] \ E) < ε`, such that `(x + tA) \ E` is infinite for every `t ≠ 0`. The word "Conditionally" in the header describes how it was derived, not an extra claim in the statement. The extra commentary (the converse, and why the hypothesis is needed) is accurate.

**FROM_WILD: NO, because the Result is a restatement.** The writeup shows in step 6 and the `reverse` lemma that `Result → Hypothesis`, with ε = 1/2. Lean also checked `Hypothesis → Result`. So the two are logically equivalent, and the Result is the Erdős similarity conjecture in a stronger-looking form. The upgrade uses only standard tools:
- **Measure close to full:** passing from "positive measure" to "almost all of [0,1]" is the usual Lebesgue-density rescaling. It's commonly stated as an easy remark in this area. Kolountzakis's measure-theoretic theorem is already phrased with E ⊂ [0,1] of measure arbitrarily close to 1 (Theorem 1.6 in the survey).
- **Infinitely many outside points:** you get this by applying the hypothesis to each tail of A and intersecting countably many rescaled sets. That's ordinary diagonal bookkeeping.

The hypothesis is not decorative: it's used essentially, once for each tail. But it is used in full, and the conclusion contains no more and no less than the conjecture itself. That's the "restatement" case the rubric marks as NO. Keeping it would mean keeping a cosmetic reformulation of an open problem, not a consequence of it.

**NOVELTY.**
- I searched for equivalent forms of the Erdős similarity conjecture: measure close to 1, density-point rescaling, and "infinitely many points outside".
- I read the 2024 survey by Jung–Lai–Mooroogen (arXiv:2412.11062). It lists related forms: full-measure universality (Prop. 3.2), Bourgain's characterization, Kolountzakis's measure-close-to-1 almost-everywhere version (Thm 1.6), Erdős points, and the "in the large" / p-large variants (Lemma 7.3). It does not state the exact combination of measure close to 1 with infinitely many outside points.
- So the exact wording isn't in the literature I found. Each ingredient is standard, though, and the statement is equivalent to the conjecture. Not being found doesn't make it worth keeping.

**Verdict:** discard. It's a cosmetic restatement of the conjecture.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv:2412.11062)](https://arxiv.org/html/2412.11062v2)
- [On the Erdős similarity problem (arXiv:1512.05607)](https://ar5iv.labs.arxiv.org/html/1512.05607)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv:2312.01319)](https://arxiv.org/pdf/2312.01319)
- [Exceptional parameters in the Erdős similarity problem (arXiv:2611.15734)](https://arxiv.org/pdf/2611.15734)
- [MathWorld: Erdős Similarity Conjecture](https://mathworld.wolfram.com/ErdosSimilarityConjecture.html)
