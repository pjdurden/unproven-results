# A Hirzebruch string manifold with a large perfect finite symmetry group containing smooth symmetries of every supersingular prime order

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [038-a-hirzebruch-string-manifold-with-a-large-perfect-finite-sym-try2.lean](038-a-hirzebruch-string-manifold-with-a-large-perfect-finite-sym-try2.lean)

## Result
There is a connected closed smooth 24-dimensional string manifold M with Â(M) = 1 and Â(M, TM) = 0, both computed by the same Chern-Weil method as in the hypothesis. A finite group G acts faithfully on M by smooth diffeomorphisms, and G has these three properties:

1. G is perfect: every homomorphism from G to an abelian group is trivial.
2. For each of the 15 supersingular primes p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}, G has an element of order exactly p. So M has a nontrivial smooth symmetry of period p.
3. |G| > 10^53.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives M together with its manifold, string and genus data. It also gives a group G acting faithfully and smoothly on M, where G is finite and simple and |G| = monsterOrder.
2. Each listed prime p is prime and divides monsterOrder. Both facts are checked by computing monsterOrder mod p.
3. For each such p, Cauchy's theorem gives an element of G of order exactly p.
4. G has no nontrivial abelian quotient. Take φ : G → A with A abelian. The kernel of φ is normal, so by simplicity it is either trivial or all of G.
   - Suppose the kernel is trivial. Then φ is injective, so G is commutative. Take an element g of order 2 from step 3. Since G is abelian, the subgroup ⟨g⟩ is normal, so it is either trivial or all of G. It is not trivial, because g ≠ 1. It is not all of G, because then |G| = 2 ≠ monsterOrder. This is a contradiction.
   - So the kernel is all of G, and φ = 1.
5. A direct computation gives |G| = monsterOrder > 10^53.
6. The manifold, string and genus data carry over unchanged, and so do finiteness, faithfulness and smoothness.

## Why the hypothesis is needed
Result is about a manifold that satisfies the Hirzebruch conditions: string, Â = 1 and Â(M, TM) = 0. Such manifolds are known to exist, but only through cobordism arguments, and those arguments say nothing about their smooth symmetries.

I know of no construction of such a manifold with a smooth symmetry of prime period 71, 59 or 47. I also know of none with a nonabelian perfect finite group of diffeomorphisms of order above 10^53. All of this information comes from the Monster action, which is the open part of the hypothesis.

Without the Hirzebruch conditions the statement would be known, because finite groups act faithfully on many manifolds. Result keeps those conditions on the same manifold that carries the action.

```lean
/-- The supersingular primes, i.e. the primes dividing the order of the Monster. -/
def supersingularPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]

def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
      (v : (p : M) → Fin 24 → TangentSpace I24 p),
      ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
        ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Function.Injective f ∧
      IsOrientedFrame f v ∧
      ahatGenus f v = 1 ∧
      ahatGenusTwisted f v = 0) ∧
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      Finite G ∧ FaithfulSMul G M ∧
      (∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)) ∧
      (∀ (A : Type) [CommGroup A] (φ : G →* A), φ = 1) ∧
      (∀ p ∈ supersingularPrimes, ∃ g : G, orderOf g = p) ∧
      10 ^ 53 < Nat.card G
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English claim agrees with Result. It says perfect (every map to an abelian group is trivial), an element of order exactly p for each of the 15 supersingular primes, |G| > 10^53, a faithful smooth action, and the same string and genus data as the Hypothesis. "Nonabelian" in the "why needed" section follows from |G| > 1 plus perfect. Nothing extra is claimed.
- **FROM_WILD: NO.** Result is the Hypothesis with the Monster condition (finite, simple, |G| = monsterOrder) replaced by consequences you can read off it:
  - perfect, because the group is nonabelian and simple;
  - elements of each prime order, by Cauchy's theorem applied to the prime factors of monsterOrder;
  - a size bound, by arithmetic.

  The manifold, string, genus, faithfulness and smoothness parts are copied over unchanged. So Result is a special case of the Hypothesis. It does depend on the open part being true, but the reasoning is textbook group theory on top of a restatement. The criteria say to answer NO when the hypothesis is used in this instantiated way. Calling this "evidence that needs the Monster action" is just the conjecture repackaged with less information. It adds nothing mathematically and is not worth keeping.
- **NOVELTY.** No source states this weakened form. The existence of such a manifold is known: Mahowald–Hopkins proved it, and Milivojević gave a rational version. The Monster action, or any large finite group of symmetries on such a manifold, is still open according to Han–Huang and related papers. "NOT FOUND" only means nobody has written down this trivial corollary. It does not make the claim new mathematics.
- **Sources:**
  - [arXiv 2103.11413](https://arxiv.org/pdf/2103.11413)
  - [NUS String24](https://blog.nus.edu.sg/mathanf/files/2022/06/String24.pdf)
  - [arXiv 1911.10534](https://arxiv.org/pdf/1911.10534)
  - [arXiv 2110.11022](https://arxiv.org/pdf/2110.11022.pdf)
  - [arXiv 1211.6949](https://arxiv.org/pdf/1211.6949)
