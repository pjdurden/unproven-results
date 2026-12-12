# A closed connected smooth 24-manifold with a faithful smooth action of a perfect, non-solvable group of order |M|

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [038-a-closed-connected-smooth-24-manifold-with-a-faithful-smooth-try1.lean](038-a-closed-connected-smooth-24-manifold-with-a-faithful-smooth-try1.lean)

## Result
There is a compact, connected, Hausdorff, smooth 24-dimensional manifold M and a finite group G with these properties:

- |G| = 2^46 · 3^20 · 5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71.
- G is perfect: its commutator subgroup [G, G] is all of G.
- G is not solvable.
- G acts faithfully on M by smooth diffeomorphisms.

So the diffeomorphism group of some closed connected 24-manifold contains a perfect, non-solvable finite subgroup of exactly the Monster's order.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives the manifold M (smooth, T2, compact, connected) and a group G acting faithfully by smooth maps. G is finite, simple, and has order `monsterOrder`. The string condition and the genus data are discarded.
2. `[G, G]` is a normal subgroup. Since G is simple, it is either trivial or all of G.
3. Suppose it is trivial. Then `⊤ ≤ centralizer ⊤`, so G is commutative.
4. `71` divides `monsterOrder`. By Sylow's theorem (`Sylow.exists_subgroup_card_pow_prime`), G has a subgroup K of order 71.
5. Because G is commutative, K is normal. Simplicity forces K to have order 1 or order `monsterOrder`. Neither equals 71, a contradiction. Hence `[G, G] = G`.
6. By induction, every term of the derived series equals G, since `G⁽ⁿ⁺¹⁾ = [G⁽ⁿ⁾, G⁽ⁿ⁾] = [G, G] = G`.
7. If G were solvable, some term of the derived series would be trivial. Then `⊤ = ⊥`, which forces `|G| = 1 ≠ monsterOrder`. So G is not solvable.
8. Repackage M, G, the action, faithfulness and smoothness together with these group-theoretic facts.

## Why the hypothesis is needed
Mathlib does not construct the Monster, or any perfect group of order `monsterOrder`. To prove the Result outright, one would have to do two things by hand:

- build such a group;
- make it act faithfully and smoothly on a closed connected 24-manifold.

Any group of this order has elements of order 71, 59 and 47. It must also be perfect, which rules out every solvable construction. The Monster's smallest nontrivial real representation has dimension 196883, so linear actions on a 24-dimensional sphere give nothing.

In the argument, the only source for G is the Monster action posited by the hypothesis. Perfectness and non-solvability are then extracted from simplicity, the order, and Sylow's theorem.

```lean
/-- Some closed connected smooth 24-manifold carries a faithful smooth action of a finite
perfect, non-solvable group whose order is exactly the order of the Monster. -/
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      Finite G ∧ Nat.card G = monsterOrder ∧ commutator G = ⊤ ∧ ¬ Group.IsSolvable G ∧
      FaithfulSMul G M ∧
      ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English text says what `Result` says and nothing more. It describes a compact, connected, Hausdorff, smooth closed 24-manifold and a finite group G of order |M| that is perfect and not solvable, acting faithfully by C^∞ maps. Calling these "diffeomorphisms" is fine, because each g has a smooth inverse g⁻¹. The English adds no extra claims.

**From wild: no.** The proof uses the hypothesis only to get some group G with the Monster's order, and Result follows from established mathematics without it:
- **The group exists.** The Monster exists (Griess 1982). It is simple and non-abelian, so it is perfect and not solvable. In Lean, the Sylow-71 step only recovers the fact that it is non-abelian.
- **A faithful smooth action on a closed connected 24-manifold exists, for any finite group G.** By Greenberg's theorem (Hurwitz-type), G acts faithfully on some closed Riemann surface Σ. A more elementary route: the Monster is 2-generated, so it is a quotient of π₁(Σ₂), and it acts freely on the corresponding finite cover of Σ₂. Let G act on Σ × T²² through the first factor and trivially on the second. This gives a faithful smooth action on a closed connected 24-manifold.

Everything specific to the wild claim is thrown away: the string structure, Â = 1, Â(M,TM) = 0, and Hirzebruch's prize-manifold setting. What survives is "the Monster exists and acts on some 24-manifold", which is classical. The only reason a hypothesis is needed at all is that Mathlib does not have the Monster, and that is a formalisation gap, not a mathematical one. The section "Why the hypothesis is needed" is misleading. Its point about the 196883-dimensional representation applies only to linear actions on spheres. It ignores the trivial surface × torus construction.

**Searches.** I ran one search, on Greenberg's theorem that every finite group acts faithfully on a compact Riemann surface. Combined with the Monster's existence, that gives Result directly, so it is known.
- [A short proof of Greenberg's Theorem (arXiv:1908.06675)](https://arxiv.org/abs/1908.06675)
- [Southampton eprint](https://eprints.soton.ac.uk/474845/)
- [Jones, AMS talk slides](https://www.rose-hulman.edu/mapub/autosurf/papersslides/tufts/Jones_GreenbergTalk%20AMS.pdf)

**Verdict:** not worth keeping. Result is a weakening of the hypothesis down to a known fact.
