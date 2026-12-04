# Knots that are n-similar for every n are isotopic

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [050-knots-that-are-n-similar-for-every-n-are-isotopic-try2.lean](050-knots-that-are-n-similar-for-every-n-are-isotopic-try2.lean)

## Result

Changing crossings in disjoint groups is Ohyama's notion of n-similarity. Call a knot K **n-similar** to a knot K' when some braid diagram D of K has n pairwise disjoint, nonempty sets of crossings C₀, …, C_{n-1} with this property: changing all the crossings in any nonempty union of the Cᵢ turns D into a diagram of K'. The diagram D may depend on n.

**Result.** If K is n-similar to K' for every n, then K and K' are isotopic. Taking K' to be the unknot gives a special case: a knot that is n-trivial for every n is the unknot.

For each fixed n, the premise can hold for distinct knots (nontrivial n-trivial knots exist for every n). Whether it can hold for all n at once without the knots being isotopic is an open question.

## How it follows from the hypothesis

1. **Flips compose.** Changing crossings at T after changing them at Y is the same as changing them at the symmetric difference Y Δ T (`flipAt_flipAt`). Changing crossings keeps the word length, validity and strand permutation, so a knot word stays a knot word (`isKnotWord_flipAt`).
2. **Finite type as a set-function property.** Fix a diagram D and set G(X) = v(D with crossings X flipped). If v has order ≤ m, then for every base set Y and every m+1 positions S, the sum Σ_{T⊆S} (-1)^{|T|} G(Y Δ T) is zero. This is the property `OrdLT U ∅ (m+1) G`. Constants have this property for every order ≥ 1 (`OrdLT_const`), and it is preserved by sums and by translating the base set.
3. **Difference over a block lowers the order.** Suppose G has order < k+1 away from a set R of used positions, and B is a block of positions disjoint from R. Then Y ↦ G(Y) − G(Y Δ B) has order < k away from R ∪ B (`OrdLT_ddiff`). The proof is by induction on B. Splitting off one crossing c gives Δ_B = Δ_c + (Δ_{B∖c} shifted by c). The single-crossing case (`OrdLT_dif_single`) puts c next to S and uses Finset's `sum_powerset_insert`.
4. **Peeling off the blocks.** Take a function g of order < n away from R and n blocks that are pairwise disjoint and disjoint from R. Suppose g vanishes at Y Δ (any nonempty union of blocks). Then g(Y) = 0 (`group_vanish`). This is an induction on n. Apply step 3 to the last block. The new function still vanishes on the nonempty unions of the remaining blocks, so the induction hypothesis gives g(Y) = g(Y Δ C_n), and the singleton union {n} gives g(Y Δ C_n) = 0.
5. **Main argument.** Take any invariant v of order m. Use the (m+1)-similarity diagram D and set g = G − v(K'). Every nonempty union of blocks gives a knot isotopic to K', so g vanishes there. Step 4 then gives v(D) = v(K'). Since D is isotopic to K, v(K) = v(K').
6. So every finite type invariant agrees on K and K', and the Hypothesis gives that they are isotopic.

## Why the hypothesis is needed

Without the Hypothesis, the Result is the open problem of whether n-similarity for all n forces isotopy. Its unknot case is Ohyama's open question of whether a knot that is n-trivial for every n must be trivial.

The premise is not known to be contradictory. For each single n, nontrivial n-trivial knots exist, and nothing known rules out one diagram family that works for all n. This is unlike a premise that known knot theory shows can never hold.

The only bridge from "every n" to isotopy is that all finite type invariants agree, and that is exactly what the Hypothesis turns into isotopy. The combinatorial part (steps 1 to 5) is proved here from scratch. It works with blocks of several crossings, whereas the frozen finite-type definition only talks about single crossings.

```lean
/-- `n`-similarity (in the sense of Ohyama), read on one braid diagram `p`: there are `n`
pairwise disjoint nonempty sets of crossings `C 0, ..., C (n-1)` of `p` such that changing
the crossings in any nonempty union of them gives a braid whose closure is isotopic to `q`. -/
def NSimilar (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ C : ℕ → Finset ℕ, (∀ i < n, (C i).Nonempty) ∧
    (∀ i < n, ∀ j < n, i ≠ j → Disjoint (C i) (C j)) ∧
    (∀ i < n, ∀ x ∈ C i, x < p.2.length) ∧
    ∀ I ⊆ Finset.range n, I.Nonempty → Isotopic (p.1, flipAt (I.biUnion C) p.2) q

/-- If the knot `K` is `n`-similar to the knot `K'` for every `n` (the diagram may depend
on `n`), then `K` and `K'` are isotopic. -/
def Result : Prop :=
  ∀ K K' : ℕ × BWord, IsKnotWord K → IsKnotWord K' →
    (∀ n : ℕ, ∃ D : ℕ × BWord, Isotopic D K ∧ IsKnotWord D ∧ NSimilar n D K') →
    Isotopic K K'
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** In both versions, D is a diagram isotopic to K and may depend on n. Both require n pairwise disjoint, nonempty sets of crossings in D, and changing the crossings in any nonempty union of them must give a diagram isotopic to K'. The conclusion is isotopy in both. The English adds no strength, and the "n-trivial for every n ⇒ unknot" remark is a correct special case. I found no mismatch.
- **From the wild part: no.** The Result is just the Hypothesis restricted to some pairs of knots. Steps 1 to 5 of the derivation re-prove a classical theorem from scratch: if K and K' are n-similar, every Vassiliev invariant of order below n takes the same value on both. Ohyama proved this for n-triviality, Taniyama's n-similarity is the generalization, and Stanford and Gusarov have equivalent versions. Any pair satisfying the Result's premise therefore already agrees on all finite type invariants, and the Hypothesis turns that into isotopy. So the Hypothesis is used only as a black box after a known lemma, and the Result is weaker than it: it covers only pairs that are n-similar for every n. That is the "special case / instantiated" situation, so the answer is NO. The Result is open on its own, but its open-ness comes entirely from the Hypothesis plus classical knot theory. Nothing new is gained from the wild assumption.
- **Novelty: known.** That classifying knots by Vassiliev invariants would settle Ohyama's question (is a knot that is n-trivial for every n the unknot?) is folklore. It is the usual reason the question is asked, and it appears in problem lists such as Ohtsuki's "Problems on invariants of knots and 3-manifolds". The step "n-similar ⇒ order < n invariants agree" is Ohyama's theorem, and a version with order ≤ n for (n+1)-similar knots is used as a lemma in later papers. I did not find this exact implication written out word for word, but every ingredient is standard and combining them is immediate.
- Search run: "Ohyama n-similar knots Vassiliev invariants order less than n coincide n-trivial for all n".

Sources:
- [Ohyama, Vassiliev invariants and similarity of knots (Proc. AMS 1995)](https://www.ams.org/proc/1995-123-01/S0002-9939-1995-1234630-2/)
- [Vassiliev invariants and rational knots of unknotting number one](https://arxiv.org/pdf/math/9909050)
- [Problems on invariants of knots and 3-manifolds](https://arxiv.org/pdf/math/0406190)
- [Pacific J. Math 200(1), 2001](https://msp.org/pjm/2001/200-1/p09.xhtml)
