# Every ordinal-indexed family of relations has a member embedding order-preservingly into a later one

- Hypothesis: #73 Vopenka's principle ([file](../../hypotheses/073-vopenka-s-principle.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [073-every-ordinal-indexed-family-of-relations-has-a-member-embed-try1.lean](073-every-ordinal-indexed-family-of-relations-has-a-member-embed-try1.lean)

## Result

Suppose that for every ordinal o you pick an arbitrary binary relation r_o on o (a directed graph whose vertices are the ordinals below o). Then some member of the family copies into a strictly later member while keeping the ordinal order. That is, there are ordinals o < o' and a strictly increasing map f : o → o' such that, for all distinct a, b < o, r_o(a, b) holds exactly when r_{o'}(f a, f b) holds.

This is a well-quasi-order statement, at the size of the whole class of ordinals, for arbitrary relations on ordinals. In L it fails: there you can attach to each ordinal a rigid graph, chosen so that no two of them embed into each other.

## How it follows from the hypothesis

1. **Coding.** For an ordinal o and a relation r on o, build one binary structure `code o r` on two disjoint copies of o (`o ⊕ o`) with a single relation R:
   - on the left copy, R is `≤`;
   - on the right copy, R is `a ≠ b ∧ r a b`;
   - from left a to right b, R is `a = b`;
   - from right to left, R never holds.

2. **Elementary maps preserve R both ways** (`emb_iff`). Any elementary embedding φ between two coded structures satisfies R(φx, φy) ↔ R(x, y). This uses Mathlib's `map_rel`.

3. **φ respects the coding** (`emb_data`).
   - R is reflexive exactly on the left copy, so φ keeps each copy on its own side.
   - The link "left a is related to right a" forces φ to act on both copies by the same map f.
   - So f preserves and reflects `≤`, and for distinct points it preserves and reflects r.

4. **Order comparison** (`ord_le`). An order embedding of o into o' gives o ≤ o'.

5. **The coding is injective in o** (`code_inj`). If `code o r = code o' r'`, the identity is an elementary embedding in both directions. Step 4 then gives o ≤ o' and o' ≤ o.

6. **The class is not set-sized** (`not_small_range`). By step 5, the ordinals inject into the range of the coding. A small range would make `Ordinal.{0}` small, which contradicts `not_small_ordinal`.

7. **Applying the hypothesis** (`main`).
   - Vopenka's principle gives distinct members `code o (r o)` and `code o' (r o')`, with an elementary embedding from the first into the second.
   - Distinct members means o ≠ o'. Step 4 gives o ≤ o', so o < o'.
   - Step 3 gives f. It is strictly increasing because it reflects `≤`, and it carries r between distinct points.

## Why the hypothesis is needed

ZFC alone cannot prove this. Under V = L there is a family of rigid graphs, one for each ordinal, none of which embeds into another. Moving each one onto an ordinal of the right size gives a family r_o with no embedding at all between different indices, order-preserving or not.

Steps 1 to 6 are ordinary ZFC bookkeeping: they only turn the family into a class of structures that is not set-sized, so that Vopenka's principle applies. The one step ZFC cannot supply is the elementary embedding between two distinct members.

```lean
def Result : Prop :=
  ∀ r : ∀ o : Ordinal.{0}, o.ToType → o.ToType → Prop,
    ∃ o o' : Ordinal.{0}, o < o' ∧
      ∃ f : o.ToType → o'.ToType, StrictMono f ∧
        ∀ a b : o.ToType, a ≠ b → (r o a b ↔ r o' (f a) (f b))
```

## Check report (separate AI call)
Lean proves the result WITHOUT the hypothesis, so it does not come from it
