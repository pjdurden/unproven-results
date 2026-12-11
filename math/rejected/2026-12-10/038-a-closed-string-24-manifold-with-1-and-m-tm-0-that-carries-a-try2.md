# A closed string 24-manifold with Â = 1 and Â(M,TM) = 0 that carries a faithful smooth action of a group of order p^k for every prime power p^k dividing the Monster's order

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [038-a-closed-string-24-manifold-with-1-and-m-tm-0-that-carries-a-try2.lean](038-a-closed-string-24-manifold-with-1-and-m-tm-0-that-carries-a-try2.lean)

## Result
There is a connected, closed, smooth 24-manifold M with the following properties:
- M is a string manifold.
- For a smooth injective map into some Euclidean space, with an oriented orthonormal frame, M has Â-genus 1 and its Â-genus twisted by the tangent bundle is 0.
- For every prime p and every k with p^k dividing 2^46 · 3^20 · 5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71, some group of order exactly p^k acts faithfully on M by smooth diffeomorphisms.

Some examples on one such manifold:
- A 2-group of order 2^46 acts faithfully by diffeomorphisms.
- A 3-group of order 3^20 acts faithfully by diffeomorphisms.
- There is a diffeomorphism of order exactly 71.

The statement never mentions the Monster.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives the manifold M with its smooth structure, Hausdorffness, compactness, connectedness, the string property and the genus data, together with a group G, a faithful G-action on M by smooth diffeomorphisms, and the facts that G is finite with |G| = monsterOrder. The first part of the Result is carried over unchanged.
2. Fix a prime p and a k with p^k dividing monsterOrder. Then p^k divides |G|.
3. By Sylow's theorem (the existence of subgroups of every prime-power order dividing |G|), G has a subgroup K with |K| = p^k.
4. Restrict the action to K: an element h of K acts on x as (h : G) • x.
5. The restricted action is faithful. If a, b in K act the same on every point, then so do the corresponding elements of G. Since G acts faithfully, they are equal in G, and so they are equal in K.
6. Each h in K acts by the same map as (h : G), which is smooth by hypothesis.

## Why the hypothesis is needed
The manifold-theoretic content in Mathlib cannot produce any closed 24-manifold with Â-genus 1. The Result also requires, on that same manifold, faithful smooth symmetry groups of orders such as 2^46, 3^20, 5^9 and 7^6, and a diffeomorphism of order 71.

The data for these symmetries comes only from the wild part: the Monster acting by diffeomorphisms on a string manifold with Â = 1 and Â(M,TM) = 0. Known string manifolds with these genus values (the ones that settle the existence half of Hirzebruch's question) are not known to have any such symmetry. The Atiyah–Hirzebruch theorem says that a nonzero Â-genus rules out circle actions on spin manifolds. So large symmetry on a manifold with Â ≠ 0 is a strong, nontrivial property.

Leaving out the Â condition would make the claim weak, which is why the Result keeps it. Sylow's theorem then turns the single Monster action into a whole family of faithful p-group actions.

```lean
/-- A connected closed smooth string 24-manifold with A-hat genus 1 and vanishing A-hat genus
twisted by the tangent bundle, such that for every prime power `p ^ k` dividing the order of
the Monster, some group of order `p ^ k` acts faithfully on it by smooth diffeomorphisms. -/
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
    ∀ p k : ℕ, p.Prime → p ^ k ∣ monsterOrder →
      ∃ (H : Type) (_ : Group H) (_ : MulAction H M),
        Nat.card H = p ^ k ∧ FaithfulSMul H M ∧
        ∀ h : H, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => h • x)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English matches the Lean Result. It states the same manifold conditions: connected, closed, smooth, string, with an existing smooth injective map into Euclidean space and an oriented frame giving Â = 1 and Â(M,TM) = 0. It also says that for every prime power p^k dividing the Monster's order, some group of exactly that order acts faithfully by smooth diffeomorphisms. The listed examples follow directly. For instance, a faithfully acting group of order 71 is cyclic, so it gives a diffeomorphism of order exactly 71. The English does not overclaim.
- **FROM_WILD: the Result is a special case of the hypothesis.** Restricting the Monster action to its Sylow-type subgroups is a standard corollary. It keeps the manifold and genus data unchanged and replaces "the Monster acts" with "each p-subgroup of the Monster acts." That is the hypothesis used in an instantiated way. The proof is: unpack, apply Sylow, restrict the action. The wild content (that the Monster as a whole acts on such a manifold) is thrown away. Only its p-local shadows are kept, one prime power at a time, each by a possibly different group.
- **The weakening may also follow from known math, though I'm not sure.** The Result asks for separate p-groups, not one group, and never uses that they fit together into a simple group. Equivariant connected-sum and surgery tricks might produce faithful p-group actions on a string manifold with these genus values without the Monster. Two facts point that way: the hypothesis's own argument (Atiyah–Hirzebruch) only rules out circle actions, and Â and Â(M,TM) are both additive under connected sum. The obstruction is getting Â ≡ 1 mod p, which needs fixed points with suitable tangent representations. I did not settle whether that can be done. Either way, the "special case" reason already gives NO.
- **Modelling.** Nothing looked vacuous. The orthonormal condition on the pushed-forward frame forces f to be an immersion, and the action maps g and g⁻¹ are both smooth, so each g is a diffeomorphism. That doesn't save the result.
- **Novelty.** Search: "Hirzebruch prize question 24-dimensional string manifold Â=1 Â(M,TM)=0 Monster group action". The literature treats the Monster action as open (Hopkins–Mahowald for existence; Milivojević's weak rational-homotopy solution; Devalapurkar's AHR-surjectivity paper conjectures Monster actions in dimensions 24n). I found no statement of this "Sylow-subgroups act" weakening. It is not of independent interest anyway.
- **Verdict.** Not worth keeping. It is a decorative corollary of the hypothesis: Sylow restriction of the assumed action.

Sources:
- [Devalapurkar, The Ando–Hopkins–Rezk orientation is surjective (arXiv:1911.10534)](https://arxiv.org/pdf/1911.10534)
- [On characteristic numbers of 24 dimensional String manifolds (arXiv:2103.11413)](https://arxiv.org/pdf/2103.11413)
- [arXiv:2110.11022](https://arxiv.org/pdf/2110.11022.pdf)
- [Mod 3 congruence and twisted signature of 24 dimensional string manifolds (arXiv:1211.6949)](https://arxiv.org/pdf/1211.6949)
- [Milivojević talk page](https://darkwing.uoregon.edu/~botvinn/Kazaras11-22.html)
