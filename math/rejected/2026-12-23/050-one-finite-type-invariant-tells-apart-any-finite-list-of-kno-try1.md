# One finite type invariant tells apart any finite list of knots

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [050-one-finite-type-invariant-tells-apart-any-finite-list-of-kno-try1.lean](050-one-finite-type-invariant-tells-apart-any-finite-list-of-kno-try1.lean)

## Result
Take any finite collection of knots, each given as a closed braid. Then there is one rational-valued knot invariant `v` of finite type (of some order `m`) such that, for any two knots `p, q` in the collection, `v p = v q` holds exactly when `p` and `q` are isotopic. So one Vassiliev invariant puts the whole collection into its isotopy classes. You do not need a separate invariant for each pair.

## How it follows from the hypothesis
1. **Crossing changes keep the knot.** Flipping crossings leaves the strand indices alone (`flipAt_fst`). So the strand permutation, validity and the knot property survive any `flipAt` (`isKnotWord_flip`). Flipping also keeps the word length (`flipAt_length`). Flipping at `insert j T` with `j ∉ T` is the same as flipping `{j}` and then `T` (`flipAt_insert`).
2. **Order only goes up.** Take an invariant of order `m` and a set `S` of `m+2` crossings. Pick `j ∈ S` and split the alternating sum by whether `j` is flipped. One half is an order `m` sum for the original braid. The other half is minus an order `m` sum for the braid with crossing `j` flipped, which is still a knot by step 1. Both halves vanish, so the invariant has order `m+1` (`ft_succ`), and by induction any higher order (`ft_mono`).
3. **Linear combinations.** If `g` and `f` are knot invariants of order `m`, so is `g + t f` for every rational `t`, because the alternating sum is linear (`ft_add`, `inv_add`). The zero function is a finite type invariant of order 0.
4. **The hypothesis separates each pair.** For two non-isotopic knots `a, b`, the contrapositive of the hypothesis gives a finite type invariant `f` with `f a ≠ f b`.
5. **Generic combination (`sep`).** Work by induction on a finite set `D` of non-isotopic pairs. Suppose `g` separates every pair in `D` and `f` separates the new pair `a`. Each pair `d` rules out at most one value of `t`, namely `-(g d₁ - g d₂)/(f d₁ - f d₂)`. Choose `t` larger than the sum of the absolute values of these bad values. Then `g + t f` separates every pair in `insert a D`. Its order is `max` of the two orders, using steps 2 and 3.
6. **Conclusion (`main`).** Apply step 5 to the non-isotopic pairs in `F × F`. Isotopic knots get equal values because `v` is an invariant. Non-isotopic knots get different values by step 5.

## Why the hypothesis is needed
For a collection of two knots, the Result says exactly that two knots with the same values for all finite type invariants are isotopic. That is the hypothesis itself, and it is proved below as `reverse`. Whether Vassiliev invariants even detect the unknot is open, so the Result cannot be proved without the hypothesis. Steps 1 to 5 are what upgrade separation pair by pair to a single invariant that works for the whole collection at once.

```lean
/-- For every finite list of knots there is a single finite type knot invariant whose
values agree on two knots of the list exactly when the knots are isotopic. -/
def Result : Prop :=
  ∀ F : Finset (ℕ × BWord), (∀ p ∈ F, IsKnotWord p) →
    ∃ v : ℕ × BWord → ℚ, IsKnotInvariant v ∧ (∃ m : ℕ, IsFiniteType v m) ∧
      ∀ p ∈ F, ∀ q ∈ F, (v p = v q ↔ Isotopic p q)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English claim says what `Result` says: for any finite set of knot words there is one rational-valued knot invariant of some finite order, and on that set it takes equal values exactly when the knots are isotopic. It claims nothing more.

**Why FROM_WILD is NO.** `Result` and `Hypothesis` are equivalent. The proposer's own `reverse` shows this: take F = {p, q} and `Result` gives back `Hypothesis`. So `Result` is a restatement of the conjecture with a routine step added on top. That step uses only standard facts:
- Vassiliev invariants of order ≤ m form a vector space.
- The filtration by order is increasing.
- To get one invariant for a whole finite set, take a generic linear combination g + t·f. Only finitely many values of t are bad, because each pair gives one hyperplane to avoid.

None of this is new mathematics, and the hypothesis is just applied to each pair. The extra content beyond the hypothesis is textbook linear algebra on a filtered vector space. All of the depth sits in the open conjecture, and `Result` is that conjecture in different words.

**Novelty.** The step from "separates each pair" to "one invariant separates a finite set" is standard folklore in the Vassiliev literature. Related completeness notions appear there, e.g. "spans all functions on any finite set of knots", and the generic-linear-combination argument is routine. The search turned up no paper that states the single-invariant form as a theorem. I'm still classing it as KNOWN because it is an immediate equivalent of the open problem, not a new consequence.

**Verdict:** not worth keeping. This is the hypothesis reworded.

Searches: one query on a single Vassiliev invariant separating a finite set of knots. Sources:
- [Wikipedia: Finite type invariant](https://en.wikipedia.org/wiki/Finite_type_invariant)
- [Introduction to Vassiliev Knot Invariants, arXiv:1103.5628](https://arxiv.org/pdf/1103.5628)
- [MathWorld: Vassiliev Invariant](https://mathworld.wolfram.com/VassilievInvariant.html)
- [Vassiliev Invariants for Torus Knots, arXiv:q-alg/9506009](https://arxiv.org/pdf/q-alg/9506009)
- [Algebraic structures of Vassiliev invariants for knot families, arXiv:2508.02385](https://arxiv.org/pdf/2508.02385)
