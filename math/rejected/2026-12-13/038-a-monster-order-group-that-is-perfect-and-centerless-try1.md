# A Monster-order group that is perfect and centerless

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [038-a-monster-order-group-that-is-perfect-and-centerless-try1.lean](038-a-monster-order-group-that-is-perfect-and-centerless-try1.lean)

## Result
There is a finite group of order |𝕄| = 2^46 · 3^20 · 5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71 that is perfect (it equals its own commutator subgroup) and has trivial center.

## How it follows from the hypothesis
1. The order |𝕄| is even and is not 2, so it is not prime (`monsterOrder_not_prime`).
2. The hypothesis gives a group G with `IsMonster G` that acts on the manifold M. So G is finite and simple, and its order is |𝕄|.
3. G is not commutative. A simple commutative finite group has prime order, and step 1 shows |𝕄| is not prime (`not_comm_of_monster`).
4. The commutator subgroup of G is normal. Because G is simple, it is either trivial or all of G. If it were trivial, G would lie in the centralizer of G, so G would be commutative. That contradicts step 3, so G is perfect (`monster_perfect_centerless`).
5. The center of G is normal, so it is either trivial or all of G. If it were all of G, any two elements would commute, which again contradicts step 3. So the center is trivial (`monster_perfect_centerless`).

## Why the hypothesis is needed
Proving the Result directly means building a perfect, centerless group of exactly this order, and something has to supply the prime factor 71. An alternating group with order divisible by 71 has a 2-part far larger than 2^46. The usual constructions would therefore need a group like PSL(2,71), plus proofs that several groups of Lie type are simple or perfect, or else the Monster itself. Mathlib proves none of these. The only such group available here is the Monster that the hypothesis says acts on M.

```lean
/-- There is a finite perfect group with trivial center whose order is that of the Monster. -/
def Result : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = monsterOrder ∧
    commutator G = ⊤ ∧ Subgroup.center G = ⊥
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English statement says exactly what `Result` says: there is a finite group of order |𝕄| with `commutator G = ⊤` and trivial center. It claims nothing beyond that.

The wild part of the hypothesis is not used. That part is the 24-dimensional string manifold with Â = 1 and Â(M,TM) = 0, carrying a smooth faithful Monster action. The proof takes only the conjunct `∃ G, IsMonster G`, which says there is a finite simple group of order |𝕄|. That conjunct is known to be true: Griess constructed the Monster in 1982 (announced 1980), and it is a finite simple group of exactly this order. A finite simple group whose order is not prime is non-abelian, so it is perfect and has trivial center. That is textbook group theory.

So `Result` is a weak, known consequence of known mathematics. The manifold, the genus conditions, the string structure and the action add nothing. The "Why the hypothesis is needed" section only argues that Mathlib lacks a construction of the Monster. That is a gap in the formal library, not mathematical dependence on the conjecture. The hypothesis is being used as a convenient way to get the Monster, and that use is decorative.

Not worth keeping.

Searches run: one query on the Monster's existence (Griess 1982), its order, and its simplicity. The results confirm all three, and the order matches. Höhn–Seysen 2025 independently computed the order.

Sources:
- [Monster group – Wikipedia](https://en.wikipedia.org/wiki/Monster_group)
- [Griess algebra – Wikipedia](https://en.wikipedia.org/wiki/Griess_algebra)
- [Robert Griess – Wikipedia](https://en.wikipedia.org/wiki/Robert_Griess)
- [The Order of the Monster Finite Simple Group (arXiv 2508.01037)](https://arxiv.org/pdf/2508.01037)
- [Monstrous Moonshine: The first twenty-five years (arXiv math/0402345)](https://arxiv.org/pdf/math/0402345)
