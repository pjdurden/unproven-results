# If Vassiliev invariants classify knots, one finite type invariant separates any finite set of distinct knots

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [050-if-vassiliev-invariants-classify-knots-one-finite-type-invar-try1.lean](050-if-vassiliev-invariants-classify-knots-one-finite-type-invar-try1.lean)

## Result

Take any finite list of knots, given as closed braids, that are pairwise non-isotopic. Then a single rational knot invariant of finite type takes a different value on each knot in the list.

The case of two knots is the separation property the hypothesis gives. The result is stronger: one finite type invariant of a single fixed order tells apart every knot in a finite family at once, for example every knot type up to a given crossing number.

## How it follows from the hypothesis

1. **Basic facts about crossing changes.** Changing crossings (`flipAt`) does not change the word length, the list of generator indices, the validity of the word or the strand permutation. So a crossing change applied to a knot word gives another knot word. Changing the crossings in `insert j T` is the same as first changing crossing `j` and then the crossings in `T`, when `j ∉ T`.
2. **The order can be raised.** Suppose `v` has order `≤ m` and `S` is a set of `m+2` crossings. Pick some `j ∈ S`. The alternating sum over `S` splits into two parts. One is the order-`m` sum over `S \ {j}` at the original knot. The other is minus the same sum at the knot with crossing `j` changed. Both parts are zero. By induction, order `≤ m` implies order `≤ m'` for every `m' ≥ m`.
3. **Linear combinations stay inside the class.** If `u` and `g` are knot invariants of finite type, then so is `u + c·g`, using the larger of the two orders from step 2. The constant function `0` is a finite type invariant.
4. **Choosing the coefficient.** Suppose `u` separates the pairs in a finite set and `g` separates one more pair. For each pair `(a,b)` with `g a ≠ g b`, there is exactly one bad value of `c`, namely `-(u a - u b)/(g a - g b)`. We take `c` to be 1 plus the sum of the absolute values of these finitely many bad values. Then `c` is not bad, and `u + c·g` separates every pair. Induction over the list of pairs gives a single invariant that separates all pairs separated by some finite type invariant.
5. **Where the hypothesis enters.** For two non-isotopic knots in the list, the contrapositive of the Hypothesis gives a finite type invariant that differs on them. Apply step 4 to all pairs from the list's elements and read off the pairwise distinct values.
6. **The converse.** Applying the Result to the list `[p, q]` gives back the Hypothesis. So the two statements are equivalent.

## Why the hypothesis is needed

Already for two knots, the Result says that finite type invariants separate every pair of non-isotopic knots. That is an open problem. It is not even known whether finite type invariants detect the unknot. The other steps (raising the order, linear combinations, avoiding finitely many bad coefficients) only spread one separating invariant per pair into a single invariant. They cannot create a separating invariant. Only the hypothesis provides one.

```lean
/-- A Vassiliev invariant: a rational knot invariant of finite type of some order. -/
def IsVassiliev (v : ℕ × BWord → ℚ) : Prop :=
  IsKnotInvariant v ∧ ∃ m : ℕ, IsFiniteType v m

/-- For any finite list of pairwise non-isotopic knots, a single Vassiliev invariant
takes pairwise distinct values on them. -/
def Result : Prop :=
  ∀ L : List (ℕ × BWord), (∀ p ∈ L, IsKnotWord p) →
    L.Pairwise (fun p q => ¬ Isotopic p q) →
    ∃ v : ℕ × BWord → ℚ, IsVassiliev v ∧ L.Pairwise (fun p q => v p ≠ v q)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English says that for any finite list of pairwise non-isotopic knot words, there is one rational knot invariant of finite type whose values on the list are pairwise distinct. That is exactly what `Result` says (`IsVassiliev v ∧ L.Pairwise (v p ≠ v q)`). Talking about "a single fixed order" adds nothing, since `IsVassiliev` already asks for some order m. The crossing-number example is just a special case of a finite list.

**From the wild part.** The proof does use the hypothesis, but only as a restatement. By the proof's own step 6, `Result` applied to `[p, q]` gives back `Hypothesis`, so the two are equivalent. Going from separating pairs to separating finite sets is routine linear algebra:
- finite type invariants of bounded order form a vector space, and the filtration is nested;
- a generic linear combination avoids finitely many bad coefficients, so it separates finitely many points once each pair is separated by something in the space.

All the depth of `Result` is the open conjecture, and the rest is the standard "pairwise separation implies finite-set separation for a vector space of functions" lemma. So the result is a reformulation of the hypothesis, not a consequence of it. Not worth keeping.

**Novelty.** Everything except the conjecture itself is textbook: the filtered vector space or algebra of Vassiliev invariants, and the fact that order ≤ m implies order ≤ m'. The step from pairs to finite sets is folklore. It is also the kind of reasoning behind the existence of a degree bound per crossing number, which is discussed in the literature on whether Vassiliev invariants distinguish knots (e.g. arXiv math/0010278, where the paper argues such a bound must exist assuming Vassiliev invariants classify knots).

I searched for "Vassiliev invariants separate finitely many knots single invariant linear combination distinguish knots up to crossing number". It turned up no paper that states this exact single-invariant form, which I'd expect, given how trivial the step is. The conjecture itself is still open (Wikipedia: Finite type invariant; Ohtsuki's problem list).

Sources:
- [The Bennequin number of n-trivial closed n-braids is negative (arXiv math/0010278)](https://arxiv.org/pdf/math/0010278)
- [On the first two Vassiliev invariants (arXiv math/0104061)](https://arxiv.org/pdf/math/0104061)
- [Introduction to Vassiliev Knot Invariants (arXiv 1103.5628)](https://arxiv.org/pdf/1103.5628)
- [Problems on invariants of knots and 3-manifolds (arXiv math/0406190)](https://arxiv.org/pdf/math/0406190)
- [Finite type invariant – Wikipedia](https://en.wikipedia.org/wiki/Finite_type_invariant)
