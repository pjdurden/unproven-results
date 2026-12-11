# A nonabelian simple group of Monster order with elements of every prime order dividing it

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [038-a-nonabelian-simple-group-of-monster-order-with-elements-of-try1.lean](038-a-nonabelian-simple-group-of-monster-order-with-elements-of-try1.lean)

## Result
There is a finite simple group G with |G| = 2^46 · 3^20 · 5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71. This group is nonabelian. For each of the 15 primes p dividing |G|, it contains an element of order exactly p.

## How it follows from the hypothesis
1. The hypothesis gives a group G that acts faithfully and smoothly on the manifold. G is finite, simple and has order `monsterOrder`. From here on only G is used; the manifold, its genera and the action play no further part.
2. Each p in the list is prime and divides `monsterOrder`, and both facts are checked numerically. Cauchy's theorem then gives an element of order exactly p.
3. G is nonabelian. Suppose instead that G is commutative, and take g of order 71 from step 2. The cyclic subgroup ⟨g⟩ is normal, because conjugation does nothing in a commutative group. Since G is simple, ⟨g⟩ is either ⊥ or ⊤.
   - If ⟨g⟩ = ⊥, then g = 1, so g has order 1, not 71.
   - If ⟨g⟩ = ⊤, then 71 = |⟨g⟩| = |G| = `monsterOrder`, which is false.

## Why the hypothesis is needed
The conclusion says that a finite simple group of order `monsterOrder` exists, which is exactly the existence of the Monster. A proof without the hypothesis would have to construct the Monster (Griess's construction). Mathlib does not have this construction, and no short argument replaces it. Everything else in the result (simplicity, an element of each prime order, nonabelianness) is derived from the group that the Monster-action clause provides.

```lean
/-- There is a nonabelian finite simple group of Monster order containing an element of
order `p` for every prime `p` dividing that order. -/
def Result : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ IsSimpleGroup G ∧ Nat.card G = monsterOrder ∧
    (∃ a b : G, a * b ≠ b * a) ∧
    ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71], ∃ g : G, orderOf g = p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text says what Result says. Result asks for a finite simple group of order `monsterOrder` that is nonabelian and has an element of order p for each of the 15 primes. "Nonabelian" and "element of every prime order" are stated in both versions. Nothing extra is claimed.

The proof does not use the wild part of the hypothesis. The manifold, the string condition, the Â-genus conditions, smoothness and faithfulness of the action all go unused. The proof only takes the group G out of the existential, and its own write-up says so in step 1. That clause amounts to "the Monster exists as an abstract group," which is a known theorem: Griess built the Monster in 1980–82 as the automorphism group of the 196,884-dimensional Griess algebra. Conway and Tits later simplified the construction. The other parts of Result are textbook facts. Cauchy's theorem gives an element of each prime order. A simple group whose order is not prime cannot be abelian. So Result is a special case of known mathematics. The fact that Mathlib doesn't contain Griess's construction is a formalization gap, not mathematical content coming from the hypothesis.

Search: "Monster group order … Griess construction existence". It confirmed that `monsterOrder` is the Monster's order and that Griess's construction proved the group exists (published 1982). The uniqueness proof is by Griess–Meierfrankenfeld–Segev.

Verdict: not worth keeping. It is a decorative use of the hypothesis to restate a known theorem.

Sources:
- [Monster group – Wikipedia](https://en.wikipedia.org/wiki/Monster_group)
- [Griess algebra – Wikipedia](https://en.wikipedia.org/wiki/Griess_algebra)
- [Griess, The Friendly Giant (Invent. Math. 1982)](https://link.springer.com/article/10.1007/BF01388521)
- [arXiv:1103.1414](https://arxiv.org/pdf/1103.1414)
- [arXiv:2508.01037](https://arxiv.org/pdf/2508.01037v1)
- [EBSCO: Griess Constructs the Monster](https://ebsco.com/research-starters/mathematics/griess-constructs-monster-last-sporadic-group)
