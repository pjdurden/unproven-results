# Knots that are Gusarov n-equivalent for every n are isotopic

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [050-knots-that-are-gusarov-n-equivalent-for-every-n-are-isotopic-try2.lean](050-knots-that-are-gusarov-n-equivalent-for-every-n-are-isotopic-try2.lean)

## Result

Let p and q be knots given as closed braids. Call p *n-equivalent* to q (Gusarov's notion) when both of these hold:

- p has n+1 nonempty, pairwise disjoint sets of crossings S_0, ..., S_n.
- For every nonempty set I of indices, changing every crossing in the union of the S_i with i in I gives a knot isotopic to q.

Result: if p is n-equivalent to q for every n, then p and q are isotopic. Taking q to be the unknot gives a special case: a knot that is n-trivial for every n is unknotted.

The premise says nothing about invariants. It only talks about changing groups of crossings. A group may hold many crossings, and only the groups have to be disjoint.

## How it follows from the hypothesis

1. **Crossing changes commute and cancel.** Changing the crossings in B and then the crossings in T is the same as changing the crossings in the symmetric difference B ∆ T (`flipAt_flipAt`). Crossing changes leave the strand permutation and the set of valid generators unchanged, so a knot word stays a knot word (`fst_flipAt`, `strandPerm_flipAt`, `isKnotWord_flipAt`).
2. **The iterated difference over groups.** Fix groups S_0, S_1, ... and a base set B. Define an alternating sum by recursion:
   - gsum(B, 0) = v(flip B).
   - gsum(B, k+1) = gsum(B, k) − gsum(B ∆ S_k, k).

   When the groups are disjoint, gsum(B, k) equals the sum over I ⊆ {0..k−1} of (−1)^|I| v(flip(B ∆ ⋃_{i∈I} S_i)) (`gsum_eq`).
3. **Main lemma: an invariant of order ≤ m kills groups.** Let v have finite type m. Take a set A of single crossings and groups S_0..S_{k−1}, with A disjoint from every group and |A| + k = m+1. Then the sum over T ⊆ A of (−1)^|T| gsum(B ∆ T, k) is 0 (`vanish`). The proof is by induction on k.
   - **Case k = 0.** A has m+1 crossings. By step 1, flip(B ∆ T) = flip_T(flip_B p). So the sum is exactly the finite type condition applied to the knot flip_B(p).
   - **Case k+1.** The last group S_k is broken down one crossing at a time, by induction on its subsets X.
     - If X = ∅, the difference is 0 trivially.
     - If X = {a} ∪ X' with a ∉ X', the difference across X splits into two parts. The first is the difference across the single crossing a. That crossing joins A, so |A| goes up by one and k goes down by one, and the outer induction gives 0. The second is the difference across X' with base B ∆ {a}, which is 0 by the inner induction.
4. **Comparing p with q.** Given m, take the m+1 groups that m-equivalence provides and apply step 3 with A = B = ∅. This gives gsum(∅, m+1) = 0. Expand it using step 2:
   - Split the index set as {m} ∪ {0..m−1}, and pair each I with I ∪ {m}.
   - Every nonempty union of groups gives a knot isotopic to q, and v is an invariant, so each such term is ±v(q).
   - For I ≠ ∅ the two terms of a pair cancel. The pair with I = ∅ leaves v(p) − v(q).

   So v(p) = v(q).
5. Step 4 holds for every invariant of every finite order, so the hypothesis gives that p and q are isotopic.

## Why the hypothesis is needed

The premise only talks about crossing changes. It controls the knot type only through step 4, which turns it into "every finite type invariant takes the same value on p and q". Going from there to isotopy is exactly the open Vassiliev conjecture. Without the hypothesis, nothing known rules out a nontrivial knot that is n-trivial for every n. The groups must be nonempty, so the premise does not trivially force p and q to be isotopic.

If one also assumes the theorems of Gusarov and Habiro, which are not proved here, the Result is equivalent to the hypothesis. Those theorems say that knots whose invariants agree up to order n are n-equivalent. So the Result restates the conjecture in terms of crossing changes. Getting there from the hypothesis takes the group-additivity argument of step 3, because the hypothesis only gives information about changing single crossings.

```lean
/-- Gusarov `n`-equivalence: there are `n+1` nonempty, pairwise disjoint sets of
crossings of `p` such that changing the crossings in any nonempty union of them
yields a knot isotopic to `q`. -/
def GusarovEquiv (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ S : ℕ → Finset ℕ,
    (∀ i ≤ n, (S i).Nonempty) ∧
    (∀ i ≤ n, ∀ j ∈ S i, j < p.2.length) ∧
    (∀ i ≤ n, ∀ i' ≤ n, i ≠ i' → Disjoint (S i) (S i')) ∧
    ∀ I ⊆ Finset.range (n + 1), I.Nonempty →
      Isotopic (p.1, flipAt (I.biUnion S) p.2) q

/-- Two knots that are Gusarov `n`-equivalent for every `n` are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ n, GusarovEquiv n p q) → Isotopic p q
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
