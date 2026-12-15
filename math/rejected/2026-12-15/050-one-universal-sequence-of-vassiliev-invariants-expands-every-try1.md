# One universal sequence of Vassiliev invariants expands every knot invariant as a unique series

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [050-one-universal-sequence-of-vassiliev-invariants-expands-every-try1.lean](050-one-universal-sequence-of-vassiliev-invariants-expands-every-try1.lean)

## Result

There is a single fixed sequence u_0, u_1, u_2, ... of rational finite type (Vassiliev) knot invariants such that:

- for each knot K, only finitely many u_k(K) are nonzero;
- every rational-valued knot invariant f, with no regularity assumed, has an expansion f(K) = Σ c_k u_k(K), valid for every knot K;
- the coefficients c_k are unique, once c_k is set to 0 for those k where u_k is identically zero.

So the unknotting number, the genus, the crossing number, or the indicator function of a single knot type would each be encoded by one sequence of rational numbers. All of them would use the same universal sequence, and each knot would see only a finite sum. This is a knot-theoretic analogue of Newton's expansion of an arbitrary function on the natural numbers in binomial coefficients.

## How it follows from the hypothesis

1. **Crossing changes preserve knot words.** Changing crossings does not alter the strand permutation or validity. Changing a set A and then a disjoint set T is the same as changing A ∪ T (`knot_flip`, `flip_flip`).
2. **Products.** If v has order ≤ m and w has order ≤ n, then vw has order ≤ m+n. This is proved by induction on the set of chosen crossings, using the discrete Leibniz rule FG − F'G' = (F − F')G + F'(G − G') (`low_mul`, `ft_mul`). Affine changes c(v − d) keep the order (`ft_affine`).
3. **Separation (the hypothesis enters here).** If two knots are not isotopic, some finite type invariant takes different values on them (`sep`).
4. **Bump invariants.** Suppose a knot K is not isotopic to any knot among the first k entries of a list. Multiplying normalized separating invariants gives one finite type invariant equal to 1 at K and 0 at all the earlier knots (`bump`).
5. **Triangular sequence.** Enumerate all braid words as e_0, e_1, .... If e_k is a knot not isotopic to an earlier one, let u_k be its bump invariant. Otherwise let u_k = 0. Then u_i(e_k) = 0 whenever i > k and e_k is a knot, which gives local finiteness (`triangular`, `fin_eval`).
6. **Existence of coefficients.** Solve the triangular system recursively (`coef`). At a new knot type the equation holds because u_k(e_k) = 1. At a repeated knot type it follows from the earlier representative by isotopy invariance.
7. **Uniqueness.** Strong induction on k, evaluating two expansions at e_k.

## Why the hypothesis is needed

The hypothesis is used in step 3 to separate non-isotopic knots, and the bump invariants cannot be built without it. The dependence is exact, because the theorem `reverse` proves that Result implies Hypothesis. If all finite type invariants agree on p and q, then every u_k agrees on them, so every series in the u_k agrees on them. Applying this to the indicator function of the isotopy class of p shows that q is in that class. An unconditional proof of Result would therefore settle the open problem itself.

Result is still not a rewording of the hypothesis. The hypothesis only says that pairs of knots can be told apart. Result gives one universal sequence, with local finiteness, that expands all invariants uniquely, and reaching it requires the product theorem and the triangular construction.

```lean
/-- There is one universal sequence `u` of finite type knot invariants such that every knot
is seen by only finitely many of them, and every rational knot invariant `f` is the sum of a
series `∑ c k * u k` with unique coefficients (normalized to `0` where `u k` is identically
zero). -/
def Result : Prop :=
  ∃ u : ℕ → ℕ × BWord → ℚ,
    (∀ k, IsKnotInvariant (u k) ∧ ∃ m, IsFiniteType (u k) m) ∧
    (∀ p, IsKnotWord p → {k : ℕ | u k p ≠ 0}.Finite) ∧
    ∀ f : ℕ × BWord → ℚ, IsKnotInvariant f →
      ∃! c : ℕ → ℚ, (∀ k, u k = 0 → c k = 0) ∧
        ∀ p, IsKnotWord p → f p = ∑ᶠ k, c k * u k p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**1. MATCH**
- The three English bullets (finite support at each knot, expansion of every rational invariant, unique normalized coefficients) match the three clauses of `Result`.
- Finite support comes from the second clause, so `∑ᶠ` is a genuine finite sum and not the junk value 0.
- In Lean, `u k = 0` means zero on all braid words, not only on knot words. This causes no mismatch. If some `u k` vanished on knots but not elsewhere, its coefficient would be free and `∃!` would fail.
- The Lean encoding of knots (Markov moves) and of finite type invariants (alternating sums over crossing changes) looks faithful.
- The claim that Result is "still not a rewording of the hypothesis" is commentary, not part of `Result`. I disagree with it, for the reasons in point 2.

**2. FROM_WILD**
- The hypothesis is genuinely used, and Result is not known unconditionally. It fails on the restatement criterion.
- The submission itself proves Result ⇔ Hypothesis (`reverse`), so Result is the same open problem in another form.
- The passage between the two is soft and uses almost no knot theory. Let X be any countable set and A any unital ℚ-algebra of functions X → ℚ. Then A separates points if and only if there is a sequence in A, finitely supported at each point, that expands every function X → ℚ uniquely (after normalization).
- The proof of that general fact is the one given here: enumerate X, multiply normalized separators into bump functions, and solve a triangular system.
- The only knot-theoretic inputs are that there are countably many knots and that products of finite type invariants are finite type. Both are standard.
- The "every invariant" clause sounds strong, but it only reflects that arbitrary functions on a countable set can be interpolated. It gives no new information about genus, unknotting number or any other invariant. The coefficients depend on an arbitrary enumeration and on chosen separators.

**3. NOVELTY**
- The core statement and its equivalence with the hypothesis are in the literature. "Approximating Jones coefficients and other link invariants by Vassiliev invariants" (arXiv math/0007093), Section 7, has:
  - Conjecture 7.1: "Vassiliev invariants separate knots."
  - Conjecture 7.2: "Every knot invariant is a limit of Vassiliev invariants."
  - It calls these "two equivalent conjectures", citing its reference [16] (Røgen), and gives the cycle 7.2 ⇒ 7.3 ⇒ 7.1 ⇒ 7.2.
- The series form is a small step from this:
  - If f = lim v_n pointwise, telescoping gives f = v_0 + Σ(v_{n+1} − v_n), a series of finite type invariants.
  - Using one universal, locally finite sequence with unique coefficients is the routine triangular-basis refinement.
- I did not find that exact packaging (one universal sequence, unique coefficients) stated verbatim. I count it as KNOWN because the substance is published and the rest is routine.
- Related sources:
  - Bar-Natan's survey asks whether finite type invariants are dense among all knot invariants and whether they separate knots.
  - arXiv math/0503185 describes density, meaning every link invariant is a pointwise limit of Vassiliev invariants, as the Vassiliev conjecture.
  - Ohtsuki's problem list has separation as Conjecture 2.5, and Problem 2.9 asks whether the signature is a limit of Vassiliev invariants.

**Searches**
- Separation versus pointwise limits and density.
- Taylor or power series and triangular bases of Vassiliev invariants.
- Newton or binomial expansions and locally finite series.
- Equivalence of the separation and limit conjectures.

**Limits of the check**
- I read math/0007093 and the problem list through a page-extraction tool. I covered only about the first half of the problem list.
- Bar-Natan's survey and math/0503185 I saw only through search summaries.
- I did not open Røgen's paper.

**URLs**
- https://arxiv.org/html/math.GT/0007093
- https://arxiv.org/pdf/math/0408182
- https://arxiv.org/pdf/math.GT/0503185
- https://ar5iv.labs.arxiv.org/html/math/0406190
- https://en.wikipedia.org/wiki/Finite_type_invariant

**Verdict:** not worth keeping as a new consequence. It is a correct formalization of a known equivalent form of the conjecture.
