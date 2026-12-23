# Every nontrivial finite action of a group of Monster order needs at least 71 points

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [038-every-nontrivial-finite-action-of-a-group-of-monster-order-n-try1.lean](038-every-nontrivial-finite-action-of-a-group-of-monster-order-n-try1.lean)

## Result
There is a finite group G of order |𝕄| = 2^46 · 3^20 · 5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71 with the following property. Whenever G acts on a finite set X and some element moves some point, X has at least 71 elements. Put another way, G has no nontrivial permutation representation of degree below 71.

## How it follows from the hypothesis
1. The hypothesis gives a group G acting on the manifold. G is finite, simple and of order `monsterOrder`. This G is the group in the Result.
2. Let X be a finite set with a G-action, and suppose g • x ≠ x for some g and x. Let φ : G → Perm X be the permutation representation `MulAction.toPermHom`.
3. φ(g) moves x, so g is not in ker φ. Hence ker φ ≠ ⊤.
4. ker φ is a normal subgroup and G is simple, so ker φ = ⊥. Hence φ is injective.
5. G is isomorphic to the subgroup φ(G) of Perm X. By Lagrange, |G| divides |Perm X| = |X|!.
6. 71 is prime and divides `monsterOrder`, so 71 divides |X|!. A prime p divides n! exactly when p ≤ n, so 71 ≤ |X|.

## Why the hypothesis is needed
Every step after step 1 uses only Mathlib: Lagrange's theorem, kernels of homomorphisms, and the fact about primes dividing factorials. The hypothesis has to supply a group of exactly this order with no proper nontrivial normal subgroups. Mathlib does not construct the Monster. A group of this order built from known pieces does not obviously work either: a quotient of order 2, or any small cyclic quotient, would already give a nontrivial action on a few points. Only the claimed Monster action provides such a G. The proof does not use the manifold data or the genus conditions.

```lean
/-- A finite group of Monster order all of whose nontrivial actions on finite sets
have at least 71 points. -/
def Result : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = monsterOrder ∧
    ∀ (X : Type) [Finite X] [MulAction G X],
      (∃ (g : G) (x : X), g • x ≠ x) → 71 ≤ Nat.card X
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The Lean `Result` says there *exists* a group G of Monster order with this property. The English body says the same thing correctly. The English title does not: it says *every* group of Monster order needs at least 71 points for any nontrivial action. That is false. Take the cyclic group of order |𝕄|: it has a quotient of order 2, so it acts nontrivially on 2 points. The title claims far more than the Lean statement, so I answer NO.
- **FROM_WILD.** The proof uses only one thing from the hypothesis: some finite simple group of order |𝕄| exists. The manifold, the string structure, the genus conditions and the smoothness of the action are never used. The proof's own write-up admits this. And that one fact is already known: the Monster exists (Griess 1982, with uniqueness from Griess–Meierfrankenfeld–Segev). So the Result is true by known mathematics. It just isn't formalized in Mathlib. The step from "simple" to "faithful action" to "|G| divides |X|!" to "71 ≤ |X|" is a textbook exercise. The wild part of the hypothesis is decoration.
- **NOVELTY / strength.** The bound of 71 is extremely weak. The smallest faithful permutation representation of the Monster has degree 97,239,461,142,009,186,000, about 10^20 points ([Wikipedia: Monster group](https://en.wikipedia.org/wiki/Monster_group); [ATLAS: M](https://brauer.maths.qmul.ac.uk/Atlas/spor/M)). The general topic is covered in [The minimal degree of permutation representations of finite groups](https://arxiv.org/pdf/1204.1668) and in [the minimal degrees of faithful representations of the sporadic simple groups and their covering groups](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/390D46FF46C7775B32EFD3ECFB98C508/S1461157000000930a.pdf/the-minimal-degrees-of-faithful-representations-of-the-sporadic-simple-groups-and-their-covering-groups.pdf). The underlying argument, that a simple group G embeds in S_n so the largest prime dividing |G| is at most n, is standard. Search used: "Monster group minimal permutation representation degree".
- **Verdict:** not worth keeping. The hypothesis only stands in for a group that already exists, and the conclusion is a weak, well-known bound.
