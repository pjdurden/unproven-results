# One integrable lower semicontinuous function that blows up along every similar copy of countably many bounded infinite patterns

- Hypothesis: #57 Erdos similarity conjecture ([file](../../hypotheses/057-erdos-similarity-conjecture.md), [Lean](../../formal/H057.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [057-one-integrable-lower-semicontinuous-function-that-blows-up-a-try1.lean](057-one-integrable-lower-semicontinuous-function-that-blows-up-a-try1.lean)

## Result
Let A_0, A_1, A_2, ... be bounded infinite sets of reals. There is a single lower semicontinuous function f from the line to [0, infinity] with finite integral (so f is finite almost everywhere) such that, for every n, every real x, every nonzero t and every bound C, infinitely many points a of A_n satisfy f(x + t a) > C.

In particular, if a_k is a sequence of distinct reals tending to 0, one integrable f satisfies limsup f(x + t a_k) = infinity for every point x and every scale t ≠ 0, with no exceptional null set of x.

## How it follows from the hypothesis
1. **Zooming.** For an infinite set B, the hypothesis gives a positive measure set E with no affine copy of B, and we may shrink it to be Borel. By the Lebesgue density theorem, some interval [x0 - r, x0 + r] has complement of E of relative measure less than δ. Rescaling this interval to [s, s+1] gives a set U of measure at most δ that meets every affine copy of B lying in [s, s+1] (`local_hit`).
2. **Localising the pattern.** A bounded infinite set A has an accumulation point p. Each punctured piece B_m, the points a of A with 0 < |a - p| < 1/(m+1), is infinite.
3. **Gluing.** Apply step 1 to every B_m and every interval [k/2, k/2 + 1], k an integer, with summable errors. Cover the union by an open set V of measure less than ε.
4. **Infinitely many hits.** Suppose only finitely many a in A had x + t a in V. For large m, B_m misses all of them. Also x + t B_m lies within 1/4 of x + t p, hence inside some [k/2, k/2 + 1]. Step 1 then yields a hit from B_m, a contradiction (`global_hit`).
5. **Summation.** For pattern n and level j, choose such an open set V(n,j) of measure less than ε(n,j)/(j+1), with the ε(n,j) having sum less than 1. The function f = sum of (j+1) times the indicator of V(n,j) is lower semicontinuous with integral less than 1, and it exceeds C at infinitely many points of every copy of A_n, using level j = C.

## Why the hypothesis is needed
The result implies the hypothesis, proved as `reverse`. For bounded A, some sublevel set {f ≤ M} has positive measure, and it contains no affine copy of A because f exceeds M somewhere on each copy. For unbounded A, the interval [0,1] works. So a proof of the result without the hypothesis would settle the Erdos similarity conjecture. The step from a single avoiding set to one integrable function, with every copy hit infinitely often at every height and for countably many patterns at once, uses the density, localisation and gluing arguments above.

```lean
/-- For any countable family of bounded infinite sets of reals there is one lower semicontinuous
function with finite integral which, on every nontrivial affine copy of every member of the
family, exceeds every bound at infinitely many points. -/
def Result : Prop :=
  ∀ A : ℕ → Set ℝ, (∀ n, (A n).Infinite ∧ Bornology.IsBounded (A n)) →
    ∃ f : ℝ → ENNReal, LowerSemicontinuous f ∧
      MeasureTheory.lintegral (MeasureTheory.volume : MeasureTheory.Measure ℝ) f < ⊤ ∧
      ∀ (n : ℕ) (x t : ℝ), t ≠ 0 → ∀ C : ℕ,
        {a : ℝ | a ∈ A n ∧ (C : ENNReal) < f (x + t * a)}.Infinite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.**
- The Lean says exactly what the first paragraph says: a countable family, each member bounded and infinite, and one lower semicontinuous f: ℝ → [0,∞] with finite integral. The set {a ∈ A_n : f(x+ta) > C} is infinite for all n, x, t ≠ 0 and C ∈ ℕ. Natural C suffices for real C.
- The "in particular" for null sequences of distinct reals follows immediately, because infinitely many points means infinitely many indices. "Finite a.e." is also immediate.
- NullMeasurableSet in the hypothesis is harmless.

**FROM_WILD.** This is a close call, decided by the "restatement" clause and the "if unsure, NO" rule.
- In its favour:
  - The result is not known mathematics. For a single bounded A it already implies that A is non-universal, and the searches found the conjecture still open in general.
  - The hypothesis is not decorative. It is applied to every tail B_m of every pattern.
- Against it, and decisive: Result is logically equivalent to Hypothesis, and the claim itself proves this as `reverse`.
  - Result ⇒ Hypothesis takes about one line: use a sublevel set {f ≤ M}. Unbounded A is trivial.
  - Hypothesis ⇒ Result is standard uniformisation: Lebesgue density and rescaling, intersection over tails, a countable union with summable errors, then Σ (j+1)·1_{V(n,j)}.
  - The function adds nothing beyond nested small open sets, and countably many patterns is countable subadditivity.
  - So this is the conjecture in a uniform large-set normal form, not a consequence in another direction.
- The amplification pattern is already in print. Corollary 6.1 of arXiv 2610.11449 covers sequences with liminf a_{n+1}/a_n > 0. It applies the single-sequence theorem to each tail with error η2^{-j-N-1} and intersects. The outcome is one compact E, for a countable family, such that every affine copy has infinitely many points outside E. What is new here is the density step that replaces its quantitative input, the gluing to the whole line, and the weighted sum.

If the criterion were only "would Result fail if the hypothesis failed", the answer would be YES.

**NOVELTY.** I found no statement with a single integrable or lower semicontinuous f satisfying limsup f(x+ta_k) = ∞ for every x and t ≠ 0, conditional or not, and no such equivalence. The set-level ingredients are known or close to known. The search was limited: the PDFs of 2412.11062 and 2607.03584 and the scispace survey were not readable. I read about 100,000 of 112,000 characters of the 2412.11062 HTML through a summariser. Corollary 6.1 was seen in excerpts. I did not read Humke–Laczkovich, Komjáth or Kolountzakis in full, so an older lemma there could contain the set-level form.

**Searches run:** equivalent formulations with integrable f and limsup; small open sets hitting all copies infinitely often, with countable families; a full solution or OpenAI manuscript in 2026; Svetic/Komjáth-type lemmas; L^1 functions with everywhere-infinite limsup along x+ta_n.

**Sources:**
- [2610.11449](https://arxiv.org/html/2610.11449): closest prior work, Cor. 6.1 (ratio-bounded null sequences; countable family, infinitely many misses)
- [2412.11062](https://arxiv.org/html/2412.11062v2): survey. It gives Bourgain's characterisation, the reduction to null sequences and full-measure reformulations; no functional version found
- [2609.04456](https://arxiv.org/abs/2609.04456): abstract only. Uniform large-set form for sets supporting Rajchman measures; not the full conjecture
- [2611.14056](https://arxiv.org/html/2611.14056): resolves the "in the large" variant; says the conjecture is open in general; none of these equivalences found
- [2611.02454](https://arxiv.org/abs/2611.02454): seen in search results only. Exposition of the OpenAI proof, geometric case only
- [2607.03584](https://arxiv.org/abs/2607.03584): seen in search results only. Two-fold sumsets with a geometric summand
- [1601.01241](https://ar5iv.arxiv.org/html/1601.01241): seen in search results only. Integrable f with limsup f(b_n x) = ∞ for x ≠ 0 under extra conditions; pure dilations, a different problem
