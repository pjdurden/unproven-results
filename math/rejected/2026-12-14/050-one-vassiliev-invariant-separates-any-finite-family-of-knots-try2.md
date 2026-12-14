# One Vassiliev invariant separates any finite family of knots

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [050-one-vassiliev-invariant-separates-any-finite-family-of-knots-try2.lean](050-one-vassiliev-invariant-separates-any-finite-family-of-knots-try2.lean)

## Result
Take any finite list of knots, each given as a closed braid. Then there is one rational-valued knot invariant `v` of finite type (Vassiliev order `m` for some `m`) with this property: any two knots in the list that `v` does not tell apart are isotopic. So one finite type invariant tells apart every non-isotopic pair in the list.

## How it follows from the hypothesis
1. **Flipping crossings.** Changing crossings keeps the length of the word and the letters' first coordinates. So the strand permutation stays the same, the word stays valid, and the closure is still a knot (`flipAt_length`, `map_flipAt`, `strandPerm_flipAt`, `valid_flipAt`, `knot_flipAt`). Flipping `insert a T` gives the same word as flipping `{a}` first and then `T` (`flipAt_insert`).
2. **Raising the order.** An invariant of order `≤ m` also has order `≤ m+1`. Pick `a ∈ S`. The alternating sum over the subsets of `S` splits into two parts: the alternating sum over the subsets of `S \ {a}` at the original knot, minus the same sum at the knot with crossing `a` flipped. Both are zero by step 1 (`ft_succ`). Repeating this gives any higher order (`ft_mono`).
3. **Combining invariants.** If `v` and `u` have order `≤ m`, then so does `v + t·u`, and it is still a knot invariant (`ft_comb`, `inv_comb`). The constant `0` is a finite type invariant.
4. **Choosing `t`.** For a finite list of pairs `(a,b)`, the equation `v a + t u a = v b + t u b` can fail to force `v a = v b` and `u a = u b` for at most one value of `t` per pair, namely `(v b − v a)/(u a − u b)`. A rational number larger than all of these values exists (`exists_gt_list`).
5. **Induction over pairs (`comb`).** Go through the pairs of knots in the list one at a time. If the next pair is isotopic, keep the current invariant `v`. If it is not, the Hypothesis, applied in contrapositive form, gives a finite type invariant `u` with `u x ≠ u y`. Raise `v` and `u` to the common order `m + k` and replace `v` by `v + t·u` with `t` from step 4. The new invariant separates this pair and every earlier one.
6. **Conclusion (`main`).** Apply step 5 to all ordered pairs of the list (`allPairs`).
7. **Converse (`reverse`).** Applying the Result to the two-element list `[p, q]` gives back the Hypothesis. So the Result is equivalent to it.

## Why the hypothesis is needed
The Result applied to the list `[p, q]` is exactly the Hypothesis for `p` and `q`, and this is proved in Lean as `reverse`. So an unconditional proof of the Result would settle the open question of whether Vassiliev invariants classify knots, including the open question of whether they detect the unknot. The Hypothesis only gives a different invariant for each non-isotopic pair, of unbounded order. The Result needs one invariant for the whole family, and getting it takes the filtration, linear-combination and choice-of-`t` steps above.

```lean
/-- For every finite list of knots there is a single finite type invariant that
distinguishes every pair of non-isotopic knots in the list. -/
def Result : Prop :=
  ∀ F : List (ℕ × BWord), (∀ p ∈ F, IsKnotWord p) →
    ∃ v : ℕ × BWord → ℚ, IsKnotInvariant v ∧ (∃ m : ℕ, IsFiniteType v m) ∧
      ∀ p ∈ F, ∀ q ∈ F, v p = v q → Isotopic p q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`: for any finite list of knot words there is one rational knot invariant `v` of some finite order `m` such that `v p = v q` implies `Isotopic p q` for every `p, q` in the list. It claims nothing extra. The claim "equivalent to the Hypothesis" matches the `reverse` lemma, since a two-element list gives back the Hypothesis for that pair.
- **From the wild part: NO, because it is a restatement.** The proof's own `reverse` step shows `Result ↔ Hypothesis`. Apply `Result` to the list `[p, q]` and you get the Hypothesis for `p` and `q`. So `Result` is the wild conjecture in another form, not a new consequence of it. The other direction (Hypothesis ⇒ Result) uses only standard facts:
  - the finite type invariants form a vector space;
  - the order filtration is nested (order ≤ m implies order ≤ m+1);
  - a generic linear combination separates finitely many points when each pair is already separated by some element of the space.

  That is routine linear algebra, the usual "separating points of a finite set" argument. The Lean work is real but the mathematics adds nothing. You learn nothing new about knots beyond the hypothesis itself.
- **Novelty.** The "one invariant per finite family" reformulation is folklore. It follows immediately from the filtration and linear-combination structure of Vassiliev invariants in standard references (Bar-Natan; Chmutov–Duzhin–Mostovoy). The search found no paper stating this exact lemma, which is expected for such a trivial corollary. It also found related known results:
  - any finite truncation of Vassiliev invariants cannot separate all knots;
  - finitely many suffice for special families, such as torus knots or k-parameter families.
- **Verdict.** Not worth keeping. It is equivalent to the hypothesis, and the Hypothesis ⇒ Result direction is standard linear algebra.

Searches: "Vassiliev invariants distinguish knots finite set single invariant linear combination separates".

Sources:
- [Finite type invariant (Wikipedia)](https://EN.wikipedia.com/wiki/Finite_type_invariant)
- [Vassiliev invariants and similarity of knots (PAMS)](https://www.ams.org/proc/1995-123-01/S0002-9939-1995-1234630-2/)
- [Finite Type Invariants (arXiv math/0408182)](https://arxiv.org/pdf/math/0408182)
- [Vassiliev Invariants for Torus Knots](https://arxiv.org/pdf/q-alg/9506009)
- [Algebraic structures of Vassiliev invariants for knot families](https://arxiv.org/pdf/2508.02385)
- [Problems on invariants of knots and 3-manifolds](https://arxiv.org/pdf/math/0406190)
- [Eisermann, twin knots note](https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/twinknot_cras.pdf)
