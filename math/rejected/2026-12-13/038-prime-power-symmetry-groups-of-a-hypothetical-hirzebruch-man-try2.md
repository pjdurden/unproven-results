# Prime-power symmetry groups of a hypothetical Hirzebruch manifold

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [038-prime-power-symmetry-groups-of-a-hypothetical-hirzebruch-man-try2.lean](038-prime-power-symmetry-groups-of-a-hypothetical-hirzebruch-man-try2.lean)

## Result
Suppose the hypothesis holds. Then there is a connected closed smooth 24-dimensional string manifold M with these properties:
- Its Â-genus is 1.
- Its Â-genus twisted by the complexified tangent bundle is 0.
- For every prime power q = p^k dividing |𝕄| = 2^46·3^20·5^9·7^6·11^2·13^3·17·19·23·29·31·41·47·59·71, some group of order exactly q acts faithfully on M by C^∞ diffeomorphisms.

Here is what that gives in particular:
- **2-group:** a faithful smooth action of a 2-group of order 2^46 on one 24-dimensional Hirzebruch-type manifold.
- **3-group:** a faithful smooth action of a 3-group of order 3^20 on the same manifold.
- **Large primes:** for each prime p in {17, 19, 23, 29, 31, 41, 47, 59, 71}, a group of order p acts faithfully. That group is cyclic, so M has a diffeomorphism of order exactly p.

## How it follows from the hypothesis
1. Unpack the hypothesis. We get the manifold M and its string structure. We also get the embedding data f, v with Â = 1 and twisted Â = 0. Finally we get a group G with a faithful action on M by C^∞ maps, where G is finite, simple, and has |G| = |𝕄|.
2. Fix a prime p and an exponent k with p^k dividing |𝕄|. Since |G| = |𝕄|, p^k divides Nat.card G.
3. Sylow's theorem (`Sylow.exists_subgroup_card_pow_prime`) gives a subgroup K of G with |K| = p^k.
4. Let K act on M by pulling back the G-action along the inclusion K → G (`MulAction.compHom`).
5. This restricted action is faithful. If two elements of K act the same way on every point, then they act the same way as elements of G, so they are equal in G and hence equal in K.
6. Each element of K acts through the same map as its image in G, and that map is C^∞ by the hypothesis. The manifold, string structure, embedding and genus data are carried over unchanged.

## Why the hypothesis is needed
The conclusion asks for a lot at once. The manifold must be closed, connected and 24-dimensional. It must be string, with Â = 1 and Â(M, TM) = 0. On top of that, it must carry faithful smooth actions of groups of every prime-power order dividing |𝕄|, including a 2-group of order 2^46 and a diffeomorphism of order 71.

Manifolds satisfying only the genus conditions are known to exist; they are the subject of Hirzebruch's prize question. Large finite symmetry groups on such manifolds are exactly the open part of the conjecture. Our step from the Monster action to these group actions is Sylow theory.

Ordinary facts about the Monster do not help. Knowing that it exists, its order, or its linear representations cannot produce any action on a string manifold with these genus values. The only source of the manifold together with its symmetries is the hypothesized Monster action on M.

```lean
/-- Every prime power dividing the order of the Monster is the order of a group acting
faithfully by smooth diffeomorphisms on one connected closed smooth 24-dimensional string
manifold with A-hat genus 1 and vanishing A-hat genus twisted by the tangent bundle. -/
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
NOTES: **Match.** The English statement says what Result says. It lists the same conditions: connected, closed, smooth, 24-dimensional, string, Â = 1, twisted Â = 0. It also states the same claim: for every prime power p^k dividing |𝕄|, some group of order p^k acts on M faithfully and smoothly. The highlighted examples are accurate. A group of order 2^46 is a 2-group. A group of order p is cyclic, so it gives a diffeomorphism of order p. The section "Why the hypothesis is needed" goes too far. It claims the Monster action is "the only source" of such symmetries, which is an unproved informal remark. Result itself does not say this, so I did not count it against MATCH.

**From the wild part.** Result is a direct weakening of the hypothesis. You restrict the Monster action to Sylow subgroups (or their subgroups of each prime-power order) using standard Sylow theory. Everything else is copied over unchanged: the manifold, the string structure, the embedding, the genus data and faithfulness. No other property of the Monster is used. Only |G| matters, and simplicity is never needed. So Result is a special case of the hypothesis, with the Monster's structure appearing only for show. It adds no mathematical content beyond the conjecture. It is a family of necessary conditions, each strictly weaker than the conjecture. It may well be open by itself, since no known Hirzebruch manifold is known to have, say, a smooth action of order 71. But being open does not make it a consequence of the wild part in any meaningful sense. It is the hypothesis with information thrown away. Under the rubric ("restatement or special case" → NO), this is NO. Not worth keeping.

**Novelty.** I ran one search: Hirzebruch prize question, 24-dimensional string manifold, Monster action, Sylow subgroups, diffeomorphisms. The literature confirms the status. Mahowald–Hopkins showed the manifold exists. Whether the Monster acts on it by diffeomorphisms is still open; a 2024 paper restates it as unresolved. I found nothing that states this particular Sylow-restriction corollary. That is not surprising, because it is too trivial to publish.

Sources:
- [Milivojević, rational Hirzebruch manifold](https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf)
- [The Ando-Hopkins-Rezk orientation is surjective (arXiv:1911.10534)](https://arxiv.org/pdf/1911.10534)
- [On characteristic numbers of 24 dimensional String manifolds (arXiv:2103.11413)](https://arxiv.org/pdf/2103.11413)
- [arXiv:2110.11022](https://arxiv.org/pdf/2110.11022.pdf)
- [Pacific J. Math. v328 n2 p05](https://msp.org/pjm/2024/328-2/pjm-v328-n2-p05-p.pdf)
