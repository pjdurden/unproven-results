# A finite nonabelian simple group with Sylow 2-subgroup of order exactly 2^46 and an element of order 71 acts faithfully and smoothly on a closed 24-manifold

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [038-a-finite-nonabelian-simple-group-with-sylow-2-subgroup-of-or-try1.lean](038-a-finite-nonabelian-simple-group-with-sylow-2-subgroup-of-or-try1.lean)

## Result
There is a finite simple group G with these properties:
- G is nonabelian.
- G has a subgroup of order 2^46, and 2^47 does not divide |G|. So its Sylow 2-subgroups have order exactly 2^46.
- G has an element of order 71.
- G acts faithfully by C^∞ diffeomorphisms on a compact, connected, smooth 24-dimensional manifold.

So some compact connected 24-manifold has a diffeomorphism of order exactly 71 that is part of a faithful action of a nonabelian simple group.

## How it follows from the hypothesis
1. Unpack the Hypothesis. This gives a manifold M that is smooth, compact and connected. It also gives a group G acting faithfully on M by smooth maps. G is finite and simple, and |G| is the Monster order 2^46·3^20·5^9·…·71. The string condition and the genus data are not used.
2. Check three facts about the order: 71 divides it, 2^46 divides it, and 2^47 does not. Each is a `norm_num` computation on remainders.
3. Cauchy's theorem (`exists_prime_orderOf_dvd_card`) gives an element g of order 71.
4. Sylow's theorem (`Sylow.exists_subgroup_card_pow_prime`) gives a subgroup of order 2^46.
5. G is nonabelian. Suppose G were commutative. Then the cyclic subgroup ⟨g⟩ would be normal. Because G is simple, ⟨g⟩ would have to be trivial (order 1) or all of G (order equal to the Monster order). Neither number is 71, so this is a contradiction.
6. The manifold, the action, faithfulness and smoothness all come straight from step 1.

## Why the hypothesis is needed
Mathlib does not construct any finite simple group with these properties. It does not have the Monster. It also does not prove simplicity for alternating groups beyond A_5 or for the relevant groups of Lie type. The Hypothesis supplies the group. The Result also asks for a faithful smooth action of that group on a closed connected 24-manifold, and that action is exactly the open part of the conjecture.

```lean
def Result : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ IsSimpleGroup G ∧
    (∃ a b : G, a * b ≠ b * a) ∧
    (∃ H : Subgroup G, Nat.card H = 2 ^ 46) ∧ ¬ (2 ^ 47 ∣ Nat.card G) ∧
    (∃ g : G, orderOf g = 71) ∧
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
      (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : MulAction G M),
      FaithfulSMul G M ∧
      ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** Most of the English matches the Lean: nonabelian, finite simple, a subgroup of order 2^46 with 2^47 not dividing |G|, an element of order 71, and a faithful C^∞ action on a compact connected 24-manifold. Two problems:
- The headline says "closed 24-manifold", but `Result` drops `T2Space`, which the Hypothesis had. It has no second-countability either. So the Lean statement allows non-Hausdorff "manifolds" and says less than the headline.
- The "Why the hypothesis is needed" section says the action in Result "is exactly the open part of the conjecture". That is false. The open part is an action on a specific manifold: string, Â = 1, Â(M, TM) = 0. Result keeps none of those conditions.

**2. FROM_WILD: NO.** Result follows from known mathematics. The wild part of the Hypothesis is not used:
- **The group.** The Monster exists (Griess 1982). It is finite, simple and nonabelian, its order is 2^46·…·71, so its Sylow 2-subgroups have order exactly 2^46, and it has elements of order 71. That Mathlib lacks the Monster is a library gap, not an open problem.
- **The action.** Greenberg's theorem says every finite group acts faithfully by conformal automorphisms on some compact Riemann surface Σ. Let the Monster act on Σ × T^22 (or Σ × S^22) through the first factor. That is a faithful, smooth action on a compact, connected, Hausdorff 24-manifold. An easier route: a faithful real representation V gives a faithful action on the sphere S(V), and dimension can be padded with a product, e.g. S(V) × S^k. Either way it is a routine exercise.
- **What the proof actually uses.** The string condition and the Â and twisted Â genera are explicitly unused. Faithfulness and smoothness are carried over unchanged. So the Hypothesis serves only as a stand-in for "the Monster exists, and some faithful smooth action exists". Both are known.

**3. NOVELTY: KNOWN.** Every finite group acts faithfully on some compact Riemann surface (Greenberg; Jones gives a short proof). With the Monster's existence, Result follows directly. Search: "every finite group acts faithfully on a compact Riemann surface Hurwitz Greenberg theorem".
- https://arxiv.org/abs/1908.06675 (Jones, "A short proof of Greenberg's Theorem")
- https://www.rose-hulman.edu/mapub/autosurf/papersslides/tufts/Jones_GreenbergTalk%20AMS.pdf
- https://arxiv.org/pdf/1003.1922 (Thm 2.1, faithful actions of finite groups on compact Riemann surfaces)

Verdict: not worth keeping. The Lean proof is correct, but the result is a known fact plus a gap in Mathlib, and the writeup's claim that it captures the open part of the conjecture is wrong.
