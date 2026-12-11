# Finitely many infinite patterns can be avoided at once inside any set of positive measure

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [057-finitely-many-infinite-patterns-can-be-avoided-at-once-insid-try2.lean](057-finitely-many-infinite-patterns-can-be-avoided-at-once-insid-try2.lean)

## Result
Let A_1, ..., A_n be finitely many infinite sets of reals, and let F be a measurable set of positive Lebesgue measure. Then F contains a measurable subset E of positive measure such that E contains no affine copy x + tA_i with t ≠ 0, for every i.

This improves the conjecture in two ways at once:
1. **Hereditary:** the avoiding set can be placed inside any given set F of positive measure.
2. **Simultaneous:** a single set E avoids several patterns together.

Neither improvement is a formal consequence of the statement:
- Taking the union of the A_i does not work. A set that avoids copies of the union has a much weaker property than avoiding each A_i.
- Intersecting separate avoiding sets does not work either, because the intersection can be null.

## How it follows from the hypothesis
1. (`avoid_mono`, `avoid_shift`) Subsets and translates of an avoiding set also avoid. Translates work because a copy x + tA inside {z : z + y ∈ E0} gives the copy (x + y) + tA inside E0.
2. (`exists_pos_slice`) This step uses Fubini. Let E0 and F be measurable sets of positive measure, and let S = {(x, y) : x ∈ F, x + y ∈ E0}.
   - Integrating over x first: each x-fibre with x in F is a translate of E0. So S has measure vol(E0)·vol(F) > 0.
   - Integrating over y first: if every y-fibre {x ∈ F : x + y ∈ E0} were null, then S would be null.
   - So some y gives vol({x ∈ F : x + y ∈ E0}) > 0.
3. (`hereditary`) Fix an infinite A and a set F of positive measure.
   - The hypothesis gives an avoiding set E0.
   - Replace E0 and F by measurable subsets that agree with them almost everywhere.
   - Step 2 gives a y such that E = {x ∈ F : x + y ∈ E0} has positive measure.
   - E lies inside F, and E avoids A by step 1.
4. (`main`) Induct on the finite family. Given E1 ⊆ F that avoids the patterns handled so far, apply step 3 inside E1 for the next pattern. The new set lies inside E1, so by step 1 it still avoids the earlier patterns.

## Why the hypothesis is needed
Take the family to be the single set A, and take F = ℝ. Then Result says exactly that A is not universal in measure. So Result implies the conjecture (theorem `reverse`), and Result cannot be proved without the hypothesis.

Every finite set is universal, by Lebesgue density. Every set in the family here is infinite, and the hypothesis is the only source of avoiding sets for them. The conjecture gives only one avoiding set per pattern. Steps 2 to 4 are the new content: they turn that into avoiding sets inside any prescribed set, and then into one set that avoids several patterns together.

```lean
/-- Finitely many infinite patterns can be avoided simultaneously by a positive-measure
subset of any given set of positive measure. -/
def Result : Prop :=
  ∀ S : Finset (Set ℝ), (∀ A ∈ S, A.Infinite) →
    ∀ F : Set ℝ, MeasurableSet F → 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) F →
      ∃ E ⊆ F, MeasurableSet E ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) E ∧
        ∀ A ∈ S, ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ E)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The statement in the "Result" paragraph is exactly the Lean `Result`: a finite family of infinite sets, any measurable F of positive measure, and a measurable E ⊆ F of positive measure containing no copy x + tAᵢ with t ≠ 0 for any i. The surrounding commentary overclaims, though. It says the result "improves the conjecture" and that neither improvement is "a formal consequence of the statement". In fact the document's own `reverse` theorem (S = {A}, F = ℝ) shows Result ⇔ Hypothesis. So Result is an equivalent form of the conjecture, not a strengthening. The theorem itself is stated correctly, so I answered YES, but that framing should be dropped.
- **From the wild part.** All of the hard content is the hypothesis itself. Getting from it to Result takes only translation invariance and Fubini (the "some y-slice of F ∩ (E₀ − y) has positive measure" trick, the same averaging argument as in Steinhaus's theorem) plus a finite induction using the fact that subsets of avoiding sets still avoid. That is routine measure theory any specialist would do in a line. Since Result is equivalent to the conjecture and the bridge is folklore, it is a restatement and not a new consequence. Treat it as a useful lemma at most, not a result worth keeping.
- **Novelty.** I couldn't find this hereditary or finite-simultaneous version stated explicitly. The 2024 survey "Fifty years of the Erdős similarity conjecture" (arXiv 2412.11062) does not state it as a proposition. Its closest items are Kolountzakis's Thm 1.6, Thm 7.1 (which avoids all geometric sequences based at 0 at once) and Lemma 6.2. The 2020 claimed proof by Cruz, Lai and Pramanik (arXiv 2001.02395) states the plain form only. The absence looks like folklore that nobody bothered to write down, not a gap in the literature.
- Searches: one web search on Erdős similarity, non-universal sets and the hereditary/Fubini form, and one read of the survey for hereditary or simultaneous statements.

Sources:
- [Fifty years of the Erdős similarity conjecture (arXiv 2412.11062)](https://arxiv.org/html/2412.11062v2)
- [A proof of the Erdős similarity conjecture (arXiv 2001.02395)](https://arxiv.org/pdf/2001.02395)
- [Erdős similarity problem via bi-Lipschitz embedding (arXiv 2312.01319)](https://arxiv.org/pdf/2312.01319)
- [On a topological Erdős similarity problem (arXiv 2207.03077)](https://arxiv.org/pdf/2207.03077)
- [The Erdős similarity conjecture and Rajchman measures (arXiv 2609.04456)](https://arxiv.org/pdf/2609.04456)
