# The Monster manifold hypothesis implies that a nonabelian finite simple group of the Monster's order exists, with an element of every prime order dividing that order

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [038-the-monster-manifold-hypothesis-implies-that-a-nonabelian-fi-try1.lean](038-the-monster-manifold-hypothesis-implies-that-a-nonabelian-fi-try1.lean)

## Result
There is a finite simple group G of order 2^46 · 3^20 · 5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71 with two properties:
- G is nonabelian.
- For each of the fifteen primes p dividing this order (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71), G has an element of order exactly p.

In plain terms, the Monster exists as an abstract group and has an element of each prime order dividing its order. Proving that the Monster exists is one of the hardest results in finite group theory, and Mathlib does not contain it.

## How it follows from the hypothesis
1. Take the hypothesis apart. Keep only the group G acting on M, with `Finite G`, `IsSimpleGroup G` and `Nat.card G = monsterOrder`. The manifold, the string structure, the genera and the smoothness of the action are not used.
2. Cauchy's theorem (Mathlib's `exists_prime_orderOf_dvd_card`, used through a `Fintype` instance) gives an element of order p for every prime p dividing |G|. For each of the fifteen primes, `norm_num` checks that p is prime and that `monsterOrder % p = 0`.
3. G is nonabelian. Let g be an element of order 71. If G were commutative, the cyclic subgroup ⟨g⟩ would be normal. Since G is simple, ⟨g⟩ would then be either the trivial subgroup or all of G.
   - It is not trivial, because g ≠ 1.
   - It is not all of G, because then |G| = orderOf g = 71, which is not `monsterOrder`.

   So G is not commutative.

## Why the hypothesis is needed
Without the hypothesis, the Result says that a finite simple group of exactly this order exists, which is the existence of the Monster. Griess's construction established that, and it is a very large computation. Mathlib contains nothing close to it and cannot build any simple group of this order. The only source of such a group here is the hypothesis's claim that the Monster acts faithfully on the manifold, which is exactly its open, wild part.

```lean
/-- The fifteen primes dividing the order of the Monster. -/
def monsterPrimes : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}

/-- A nonabelian finite simple group of the Monster's order exists, and it has an element
of order `p` for each prime `p` dividing that order. -/
def Result : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ IsSimpleGroup G ∧ Nat.card G = monsterOrder ∧
    (∃ a b : G, a * b ≠ b * a) ∧
    ∀ p ∈ monsterPrimes, ∃ g : G, orderOf g = p
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim matches the Lean Result: a finite simple group of exactly the Monster's order exists, it is nonabelian, and it has an element of order p for each of the 15 primes p. The English adds nothing beyond that.

The Result does not rest on the wild part of the hypothesis. Its truth is known mathematics:
- **Existence of the group:** Griess constructed the Monster in 1982 ("The Friendly Giant", Invent. Math. 69, 1–102), and Conway and Tits later simplified the construction.
- **Elements of each prime order:** this follows from Cauchy's theorem.
- **Nonabelian:** this is immediate, since the order is not prime.

The derivation throws away everything that is open: the manifold, the string condition, both genera, and the smoothness of the action. It keeps only "there is a group G with IsMonster G", which is a known fact that Mathlib happens to lack. The submission's case under "Why the hypothesis is needed" confuses "not in Mathlib" with "open". The hypothesis is used only as a source for a known object, so the use is decorative. Nothing about a Monster action on a 24-manifold, or about moonshine, gets used or tested. Not worth keeping.

The search found Griess's construction and the order factorization. It did not find a source for the element orders, but none is needed, because they follow from Cauchy's theorem.

Sources:
- [Monster group (Wikipedia)](https://en.wikipedia.org/wiki/Monster_group)
- [Griess algebra (Wikipedia)](https://en.wikipedia.org/wiki/Griess_algebra)
- [Griess, The Friendly Giant, Invent. Math. 1982 (PDF)](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/46608/222_2005_Article_BF01389186.pdf;jsessionid=A0025B586E5FDE4CACE9C0DF1BEFB97C?sequence=1)
- [Robert Griess (nLab)](https://ncatlab.org/nlab/show/Robert%20Griess)
- [Griess Constructs the Monster (EBSCO)](https://ebsco.com/research-starters/mathematics/griess-constructs-monster-last-sporadic-group)
