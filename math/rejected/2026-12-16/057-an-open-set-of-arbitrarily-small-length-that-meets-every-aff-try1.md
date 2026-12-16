# An open set of arbitrarily small length that meets every affine copy of countably many bounded infinite patterns infinitely often

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [057-an-open-set-of-arbitrarily-small-length-that-meets-every-aff-try1.lean](057-an-open-set-of-arbitrarily-small-length-that-meets-every-aff-try1.lean)

## Result

Let A_0, A_1, A_2, ... be any sequence of bounded infinite sets of reals, and let ε > 0. Then there is one open set U in the real line, of total length less than ε, such that for every n, every real x and every t ≠ 0, the affine copy x + t A_n meets U in infinitely many points.

So a single open set of tiny total length catches every copy of every listed pattern, at every location and every scale, infinitely often. The hypothesis only offers, for one pattern at a time, some set of positive measure (possibly minute) that avoids its copies.

Boundedness cannot be dropped. If A is the set of natural numbers and U has finite length, Borel-Cantelli shows that for almost every x only finitely many of the points x + n lie in U.

## How it follows from the hypothesis

1. **Accumulation (`acc`).** By compactness, each bounded infinite A_n has a point p_n such that every ball around p_n contains infinitely many points of A_n.
2. **Shrinking pieces (`shrink`).** For each m, let T(n,m) be the points of A_n within 1/(m+1) of p_n, with p_n removed. Each T(n,m) is infinite, so the hypothesis gives a set E of positive measure containing no affine copy of T(n,m).
3. **Zooming (`zoom`).** Take a Lebesgue density point z of a measurable part of E. At a small scale r, the complement of E fills an arbitrarily small proportion of the interval of radius r around z. Rescale this interval to [c-1, c+1]. Avoiding affine copies is an affine invariant property, so the rescaled complement is a set B of measure at most δ that meets every copy of T(n,m) lying inside [c-1, c+1].
4. **Countable assembly.** Do this for all triples (n, j, m) with centre c = j an integer, with bounds δ(n,j,m) whose sum is less than ε. The union of the sets B has measure less than ε, and outer regularity encloses it in an open set U of measure less than ε.
5. **Every copy is caught infinitely often.** Given x and t ≠ 0, put y = x + t p_n and let j be the integer nearest y. Suppose x + t A_n met U in only finitely many points. Then some ball around y contains none of them except possibly y itself. For large m, the copy x + t T(n,m) lies in that ball and in [j-1, j+1], and it omits y. By step 3 it meets U, a contradiction.

## Why the hypothesis is needed

The result implies the hypothesis, and this is proved below as `reverse`. If A is bounded, apply the result to the constant sequence A with ε = 1 and take E = [0,1] \ U. This has positive measure and contains no affine copy of A. If A is unbounded, E = [0,1] already works. Hence an outright proof of the result would settle the Erdos similarity conjecture, which is open.

```lean
/-- For every sequence of bounded infinite sets of reals and every `ε > 0` there is an open set of
length less than `ε` meeting every nondegenerate affine copy of every set of the sequence in
infinitely many points. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ n, (A n).Infinite ∧ Bornology.IsBounded (A n)) →
    ∀ ε : ℝ, 0 < ε →
      ∃ U : Set ℝ, IsOpen U ∧
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) U < ENNReal.ofReal ε ∧
        ∀ (n : ℕ) (x t : ℝ), t ≠ 0 → (affineCopy x t (A n) ∩ U).Infinite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English says what `Result` says: a sequence of bounded infinite sets, any ε > 0, and one open U of measure less than ε. Every copy x + tA_n with t ≠ 0 meets U in infinitely many points. The boundedness remark is commentary outside `Result`, and it is correct: for A = ℕ and U of finite length, Borel-Cantelli gives finitely many hits for almost every x.

**From wild.** `Result` does need the conjecture. It implies the hypothesis, so it is not provable from known mathematics. It fails on the restatement clause instead:
- The submission proves the converse itself (`reverse`), so `Result` is equivalent to the hypothesis. It is the conjecture in hitting-set form, not a new consequence.
- Every strengthening is routine:
  - Small measure comes from Lebesgue density, rescaling and a countable union.
  - Openness comes from outer regularity.
  - Infinitely many hits come from applying the conjecture to the pieces of A_n near an accumulation point.
  - Countably many patterns come from splitting ε into a summable series and taking a union.
- None of these steps says anything new about which patterns are avoidable.

**Novelty.** The single-pattern content is in Chlebík, "On the Erdős similarity problem", arXiv 1512.05607. I read it through an automated extraction of the ar5iv page, so check the numbering and wording against the PDF.
- **Section 1:** X is non-universal with respect to sets with complement of finite measure if and only if, for every ε > 0, there is a measurable (equivalently open) G with λ(G) < ε that intersects all similar copies of X. For bounded sets, this is said to be equivalent to ordinary non-universality. The small complement is built as a countable union of similar copies of complements, the same idea as steps 3 and 4.
- **Theorem 2(i):** the closed-set form, with a closed C containing no similar copy of X and λ(ℝ∖C) < ε.
- **Proposition 1(xiv) and Theorem 4:** the "infinitely many points" form, where every similar copy of X meets the open set G in an infinite set.

I did not find the version for a sequence of patterns stated explicitly. It follows in one line from the single-pattern version: take U_n of measure less than ε/2^(n+1) for A_n and let U be the union. I therefore count the result as known.

**Searches.**
- I ran two web searches: one on equivalent forms with small open sets and countably many sequences, the other on measure universality, small complements, countable families and density.
- In the survey (arXiv 2412.11062v2), the extraction found no small-open-set form and no general countable-family form. The last 12,000 or so characters were not read.
- The PDFs of arXiv 2607.03584 and 2611.02454 could not be read by the tool, so I did not check their contents. A search summary says 2611.02454 uses the same hitting-set reduction and adds the measures of small sets that handle different families of copies.

**Verdict.** Not worth keeping as a new consequence. At most, it is a formalized lemma recording a known equivalent form of the conjecture.

**URLs.**
- [Chlebík, ar5iv](https://ar5iv.labs.arxiv.org/html/1512.05607)
- [Chlebík, arXiv PDF](https://arxiv.org/pdf/1512.05607)
- [Fifty years of the Erdős similarity conjecture](https://arxiv.org/html/2412.11062v2)
- [Exposition of the geometric case](https://arxiv.org/pdf/2611.02454)
- [Two-fold sumsets with a geometric summand](https://arxiv.org/pdf/2607.03584)
