# Knots that are n-similar for every n are isotopic

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [050-knots-that-are-n-similar-for-every-n-are-isotopic-try2.lean](050-knots-that-are-n-similar-for-every-n-are-isotopic-try2.lean)

## Result

Ohyama's similarity relation, stated for braid diagrams: a knot p is **n-similar** to a knot q if p has a braid diagram p′ with n pairwise disjoint, nonempty sets of crossings C₁,…,Cₙ, such that changing all crossings in any nonempty union of these sets turns p′ into a diagram of q.

**Result.** If a knot p is n-similar to a knot q for every n, then p and q are isotopic.

Taking q to be the unknot gives a special case: a knot that is n-trivial in Ohyama's sense for every n is the unknot. The statement only talks about crossing changes and isotopy. It does not mention invariants.

## How it follows from the hypothesis

Fix a knot invariant v of finite type of order m, and set g(R) = v(p′ with the crossings in R changed).

1. **Flips.** Changing crossings does not change the strand permutation or validity, so the result is still a knot word. Changing the crossings in R and then in a disjoint set T is the same as changing R ∪ T (`knot_flip`, `flipAt_flipAt`).
2. **Base vanishing.** Apply the finite-type condition at every intermediate diagram p′_R. For every R and every set S of m+1 crossings disjoint from R, Σ_{T⊆S} (-1)^{|T|} g(R ∪ T) = 0 (`ord_of_ft`). Call this "vanishing of order m+1 away from ∅".
3. **Absorbing a group.** Suppose g vanishes at order k+1 for sets S kept away from F, and C is disjoint from F. Then h(R) = g(R) − g(R ∪ C) vanishes at order k away from F ∪ C (`ord_step`). The proof is by induction on C. Write C = C′ ∪ {c}. Then h is the sum of the C′ difference and the single-crossing difference based at R ∪ C′. The single-crossing term is an (k+1)-fold sum over S ∪ {c}. This uses `Finset.sum_powerset_insert`.
4. **Iterated group difference.** Define the iterated difference recursively: D(C::Cs, R) = D(Cs, R) − D(Cs, R ∪ C). Differencing over the head group is the same as running the tail recursion on g(·) − g(· ∪ C) (`GDiff_sub`). Combined with step 3, induction on the list shows that the iterated difference over m+1 pairwise disjoint groups vanishes (`GDiff_vanish`).
5. **Evaluation.** If every nonempty sub-collection of the groups yields q, the recursion collapses. The iterated difference at ∅ equals g(∅) − v(q) = v(p′) − v(q) (`GDiff_const`, `GDiff_eval`).
6. **Conclusion.** Use (m+1)-similarity. Steps 4 and 5 give v(p′) = v(q), and invariance gives v(p) = v(p′). So every finite type invariant takes the same value on p and q, and the Hypothesis gives that p and q are isotopic.

## Why the hypothesis is needed

Take q to be the unknot. Then the Result says that a knot which is n-trivial for every n must be trivial. Ohyama constructed nontrivial n-trivial knots for each single n. Whether some nontrivial knot is n-trivial for all n at once is an open question. Through the Goussarov–Habiro theory, it is equivalent to finite type invariants detecting the unknot, which is itself open.

No geometric or topological argument is known that turns "infinitely many layers of crossing-change coincidences" into an isotopy. The only route used here is the one the Hypothesis provides: those coincidences force every finite type invariant to agree, and the Hypothesis turns that agreement into isotopy.

```lean
/-- `p` is `n`-similar to `q`: some braid diagram `p'` of `p` carries `n` pairwise disjoint
nonempty sets of crossings such that changing the crossings in any nonempty union of
these sets yields a diagram of `q`. -/
def NSimilar (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧
    ∃ Cs : List (Finset ℕ), Cs.length = n ∧ Cs.Pairwise Disjoint ∧
      (∀ C ∈ Cs, C.Nonempty ∧ ∀ j ∈ C, j < p'.2.length) ∧
      ∀ J : List (Finset ℕ), J.Sublist Cs → J ≠ [] →
        Isotopic (p'.1, flipAt (J.foldr (· ∪ ·) ∅) p'.2) q

/-- Two knots such that the first is `n`-similar to the second for every `n` are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q → (∀ n, NSimilar n p q) → Isotopic p q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as the Lean `NSimilar`/`Result`. The diagram p′ is isotopic to p and is a knot word. Cs is a list of n pairwise disjoint, nonempty sets of crossing indices. Changing the crossings in any nonempty sub-collection gives a diagram isotopic to q. If p is n-similar to q for every n, then p and q are isotopic. The English claims nothing beyond this. The q = unknot remark is just a special case of the statement.

- **Why FROM_WILD is NO: the Result is a known equivalent form of the Hypothesis.**
  - The derivation (n-similar ⇒ all finite type invariants of order < n agree) is Ohyama's and Taniyama's standard theorem from 1990–1992, re-proved here for braids. This direction is known mathematics.
  - Habiro and Stanford showed the converse independently. If two knots share all Vassiliev invariants of order < n, they are LCS_n-equivalent, and LCS_n-equivalent knots are n-similar.
  - Put together, "n-similar for every n" is equivalent to "every finite type invariant agrees". So the Result is not a weaker consequence of the Hypothesis. Up to known theorems, it is the Hypothesis restated with the quantifier over invariants traded for a combinatorial condition.
  - The Hypothesis is used in a real way, not a decorative one. But the reduction is classical, and the Result is as open as the Hypothesis because it is the same problem.
  - The submission's own "Why the hypothesis is needed" section concedes this: it says the Result is equivalent to the open problem through Goussarov–Habiro.

- **Why NOVELTY is KNOWN.**
  - Jeong and Park's problem list, in Ohtsuki's "Problems on invariants of knots and 3-manifolds", records that LCS_n-equivalence implies n-similarity.
  - The same list asks whether the similarity index of two distinct knots is always finite, and states that this is equivalent to Bar-Natan's question of whether Vassiliev invariants distinguish all knots.
  - That is exactly Result ⇔ Hypothesis, already in print.
  - Search used: "Ohyama n-similar knots Vassiliev invariants C_n-equivalence Habiro n-trivial for all n unknot".

- **Verdict:** not worth keeping. It is a known reformulation of the Vassiliev conjecture together with the classical Ohyama argument, now formalised for braids. The Lean formalisation is careful work, but the Result adds no new mathematics.

Sources:
- [Vassiliev invariants and similarity of knots (Proc. AMS 1995)](https://www.ams.org/proc/1995-123-01/S0002-9939-1995-1234630-2/)
- [Problems on invariants of knots and 3-manifolds (Ohtsuki, ed.)](https://arxiv.org/pdf/math/0406190)
- [Realization of Vassiliev invariants by unknotting number one knots](https://projecteuclid.org/journals/tokyo-journal-of-mathematics/volume-25/issue-1/Realization-of-Vassiliev-Invariants-by-Unknotting-Number-One/10.3836/tjm/1244208933.full)
- [Vassiliev invariants and rational knots of unknotting number one](https://arxiv.org/pdf/math/9909050)
- [arXiv 2004.14785](https://arxiv.org/pdf/2004.14785)
- [Finite type invariant (Wikipedia)](https://en.wikipedia.org/wiki/Finite_type_invariant)
