# A knot that collapses to K under every nonempty set of crossing changes, for arbitrarily many crossings, is K

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [050-a-knot-that-collapses-to-k-under-every-nonempty-set-of-cross-try2.lean](050-a-knot-that-collapses-to-k-under-every-nonempty-set-of-cross-try2.lean)

## Result
Fix knots P and K, given as closed braid words. Suppose that for every n there is a diagram of P with n crossings such that changing any nonempty subset of those crossings turns P into K. Then P is isotopic to K.

The case where K is the unknot is a single-crossing version of Ohyama's "n-trivial for every n" condition. The conclusion in that case is that such a knot is unknotted. No unconditional argument is known that gets an isotopy from this kind of crossing-change data.

## How it follows from the hypothesis
1. Changing crossings keeps a knot word a knot word. `flipAt` only changes the signs of letters. So the list of generator indices stays the same (`flip_fst`), the word stays valid (`valid_flip`) and the strand permutation stays the same (`strandPerm_flip`). Together these give `knot_flip`.
2. For a nonempty finite set S, the alternating sum of (-1)^|T| over all subsets T of S is 0 (`alt_sum_zero`). The proof splits the powerset at one element a of S.
3. Key lemma (`key`). Let v be a knot invariant of order at most m. Let D be a diagram with m+1 crossings S such that flipping any nonempty subset of S gives K. Then v(D) = v(K). The finite type condition says that the sum over subsets T of S of (-1)^|T| v(flip_T D) is 0. Split off T = empty, where flip_∅ D = D (`flipAt_empty`). Every other term equals (-1)^|T| v(K), by step 1 and isotopy invariance. By step 2, the coefficients of those other terms add up to -1. So v(D) - v(K) = 0.
4. Main proof. Take any Vassiliev invariant v of order m. Apply the assumption with n = m+1 to get a diagram D of P and the set S. Isotopy invariance gives v(P) = v(D), and step 3 gives v(D) = v(K). So every finite type invariant agrees on P and K, and the Hypothesis says P and K are isotopic.

## Why the hypothesis is needed
The assumption only says what happens after crossing changes. It never gives a sequence of Markov moves from P to K. Even the case n = 1 (one crossing change turns P into K) says nothing about whether P and K are isotopic. Steps 1 to 3 hold without the Hypothesis, and together they show only that P and K cannot be told apart by any finite type invariant. The Hypothesis is the only step that turns "indistinguishable by every finite type invariant" into an actual isotopy, so without it nothing connects the assumption to the conclusion `Isotopic p q`.

```lean
/-- For every `n`, the knot `p` has a diagram `p'` with `n` marked crossings such that
changing any nonempty subset of them yields a knot isotopic to `q`; then `p` is
isotopic to `q`. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ n : ℕ, ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧
      ∃ S : Finset ℕ, S.card = n ∧ (∀ j ∈ S, j < p'.2.length) ∧
        ∀ T ⊆ S, T.Nonempty → Isotopic (p'.1, flipAt T p'.2) q) →
    Isotopic p q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is not worth keeping. Result is a published, unconditional theorem.

- **Match:** The English statement says the same thing as the Lean `Result`. For every n there is a diagram p′ of P, isotopic to P, with n marked crossings such that changing any nonempty subset of them gives K. Then P ≅ K. That is the standard notion "P is n-adjacent to K for all n" (Askitas–Kalfagianni, Kalfagianni–Lin). The n = 0 case is vacuous, which is harmless. One problem in the write-up: it says "No unconditional argument is known that gets an isotopy from this kind of crossing-change data." That is false (see below). It is commentary, not part of the statement, so it doesn't change MATCH.
- **From wild:** No. Kalfagianni and Lin, "Knot adjacency, genus and essential tori," Pacific J. Math. 228 (2006), prove exactly this without any conjecture. For non-isotopic K and K′ there is a constant C(K, K′) such that K being n-adjacent to K′ forces n ≤ C. So if K is n-adjacent to K′ for every n, they are isotopic. The authors themselves call this a partial check of Vassiliev's conjecture. A later arXiv version gives an explicit bound: if g(K) > g(K′), then n ≤ 6g(K) − 3. I didn't check whether that bound made it into the published version. The case where K′ is the unknot was handled earlier by Askitas–Kalfagianni and Ohyama.
- **How the hypothesis is used:** The Lean proof only shows that n-adjacency for all n makes every finite-type invariant agree, which is a standard fact. It then applies the Vassiliev classification conjecture to get the isotopy. So the wild hypothesis gives a known theorem a conditional proof it doesn't need. Its conclusion is already true without it.
- **Searches:** one search, "Kalfagianni Lin knot adjacency n-adjacent for all n isotopic", which surfaced all the sources below.

Sources:
- [arXiv math/0403024 (Kalfagianni–Lin)](https://arxiv.org/abs/math/0403024)
- [PDF](https://arxiv.org/pdf/math/0403024)
- [Pacific J. Math. 228(2), 2006](https://msp.org/pjm/2006/228-2/p03.xhtml)
- [arXiv math/0308168](https://arxiv.org/abs/math/0308168)
- [arXiv 2603.08597 (n-adjacency graph survey)](https://arxiv.org/pdf/2603.08597)
