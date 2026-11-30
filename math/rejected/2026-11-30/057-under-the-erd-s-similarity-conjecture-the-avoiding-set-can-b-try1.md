# Under the Erdős similarity conjecture, the avoiding set can be taken compact

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [057-under-the-erd-s-similarity-conjecture-the-avoiding-set-can-b-try1.lean](057-under-the-erd-s-similarity-conjecture-the-avoiding-set-can-b-try1.lean)

## Result
Let A be any infinite set of reals. Then some **compact** set K ⊆ ℝ of positive Lebesgue measure contains no affine copy x + tA with t ≠ 0.

The hypothesis only gives a null-measurable set E of positive measure, and E can be badly behaved: unbounded, not Borel, and possibly of infinite measure. The Result says a closed, bounded set can do the same job.

## How it follows from the hypothesis
1. Apply the hypothesis to A. This gives a null-measurable set E with vol(E) > 0 that contains no affine copy of A.
2. E contains a Borel measurable set F that agrees with E almost everywhere (`exists_measurable_subset_ae_eq`). So vol(F) = vol(E) > 0.
3. Some bounded piece of F still has positive measure. ℝ is the union of the intervals [-n, n] for n ∈ ℕ. If every piece F ∩ [-n, n] were null, then F would be a countable union of null sets, and so F would be null. Hence some G = F ∩ [-n, n] has vol(G) > 0. G is measurable, and its measure is finite because it lies inside an interval.
4. Lebesgue measure is inner regular on measurable sets of finite measure. This gives a compact K ⊆ G with vol(K) > 0.
5. If an affine copy of A were inside K, it would also be inside G ⊆ F ⊆ E. That contradicts step 1.

The converse also holds, because compact sets are measurable. So the Result is equivalent to the hypothesis.

## Why the hypothesis is needed
Every step above except step 1 is basic measure theory. Without the hypothesis, the Result says that no infinite set is "universal in measure" for compact sets. That is the open Erdős problem itself, in a form at least as strong as the original. For example, it covers A = {2^{-n}}, a case that is still open.

The `reverse` theorem in the Lean proof makes this dependence formal: a direct proof of the Result would also prove the Erdős similarity conjecture.

```lean
/-- For every infinite set `A` of reals there is a compact set of positive Lebesgue measure
containing no affine copy `x + t A` with `t ≠ 0`. -/
def Result : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∃ K : Set ℝ, IsCompact K ∧ 0 < (MeasureTheory.volume : MeasureTheory.Measure ℝ) K ∧
      ∀ x t : ℝ, t ≠ 0 → ¬ (affineCopy x t A ⊆ K)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English statement says the same thing as `Result`: for every infinite A there is a compact K with positive measure that contains no affine copy x + tA with t ≠ 0. The side remarks are also accurate. The converse does hold, since compact sets are measurable, and A = {2^{-n}} is still an open case.
- **FROM_WILD:** NO, because this is only a restatement. The steps from the hypothesis to the Result are standard measure theory: take a measurable subset that equals E almost everywhere, cut it down to a bounded piece, and use inner regularity to get a compact set. The write-up itself says the two statements are equivalent. So the Result is just the conjecture in its usual compact-set form, and the hypothesis is used only to hand over the set E. It is not a consequence of the wild part.
- **NOVELTY:** The reduction to compact (or closed) sets is standard in this literature:
  - Lemma A.1 of [arXiv 2204.12720](https://arxiv.org/pdf/2204.12720) states that A is universal if and only if every compact set of positive measure contains a nontrivial affine copy of A.
  - Chlebík ([arXiv 1512.05607](https://arxiv.org/pdf/1512.05607), [ar5iv](https://ar5iv.labs.arxiv.org/html/1512.05607)) notes that a measurable witness set can be assumed closed without loss of generality.
  - The 2024 survey ([arXiv 2412.11062](https://ar5iv.labs.arxiv.org/html/2412.11062)) uses the same setup.
  - Searched: "Erdős similarity conjecture equivalent formulation compact set positive measure no affine copy, without loss of generality closed set".
- **Verdict:** Not worth keeping. It is a regularity rephrasing of the hypothesis and gives no new consequence.
