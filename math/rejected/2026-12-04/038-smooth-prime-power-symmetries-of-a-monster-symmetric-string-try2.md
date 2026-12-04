# Smooth prime-power symmetries of a Monster-symmetric string manifold with Â = 1

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [038-smooth-prime-power-symmetries-of-a-monster-symmetric-string-try2.lean](038-smooth-prime-power-symmetries-of-a-monster-symmetric-string-try2.lean)

## Result
There is a connected closed smooth 24-dimensional string manifold M with these properties:
- M has an embedding in Euclidean space and an orientation for which Â(M) = 1 and Â(M, TM) = 0.
- For every prime power pⁿ dividing the order of the Monster, some group of order exactly pⁿ acts faithfully on M by smooth maps. Examples are 2⁴⁶, 3²⁰, 5⁹, 7⁶, 11², 13³ and 71.
- For every prime p dividing the order of the Monster, M has a smooth self-map g that is not the identity and satisfies gᵖ = id. In particular M has a smooth map of exact period 71, one of period 59 and one of period 47.

All three properties hold for the same manifold. It has the same string structure and the same vanishing genus as in the hypothesis.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives the manifold M with its string structure and the embedding and frame data with Â = 1 and twisted Â = 0. It also gives a group G with a faithful action on M by C^∞ maps, where G is finite, simple and of order `monsterOrder`. The first two conjuncts of the result are carried over unchanged.
2. Prime powers. Take a prime p with pⁿ dividing `monsterOrder`, which equals |G|. Sylow's theorem gives a subgroup K ≤ G of order exactly pⁿ.
3. K acts on M by restricting the action of G. The restriction is still faithful: if k₁ and k₂ act the same way, then as elements of G they act the same way, so k₁ = k₂. Each k ∈ K acts as the smooth map of its image in G, so the action is still smooth.
4. Periodic maps. Take a prime p dividing |G|. Cauchy's theorem gives x ∈ G of order p. Then x ≠ 1, because orderOf 1 = 1 < p.
5. Let g = (x • ·). This map is smooth by the hypothesis. By induction on k, the k-th iterate of g is (x^k • ·). So gᵖ = (xᵖ • ·) = (1 • ·) = id.
6. g is not the identity. If it were, then x and 1 would act the same way on M, and faithfulness would force x = 1. This contradicts step 4.

## Why the hypothesis is needed
Monster-order groups acting on 24-manifolds are easy to get on their own. What the hypothesis adds is that the action is on a string manifold with Â = 1 and Â(M, TM) = 0. Every conjunct of the result is about that same manifold. Without the hypothesis, no closed string 24-manifold with Â = 1 is known to have any nontrivial smooth action of a group of order 2⁴⁶, or a smooth map of period 71. Hirzebruch's manifold is such a manifold, and nobody has built a symmetry of either kind on it.

The data that is not wild (the manifold with its genera) and the group-theoretic tools (Sylow, Cauchy) give nothing about symmetries by themselves. The symmetries come only from the Monster action in the hypothesis. The proof restricts that action to Sylow subgroups and to cyclic subgroups of prime order, and checks that faithfulness and smoothness survive the restriction.

```lean
/-- A connected closed smooth 24-dimensional string manifold with A-hat genus 1 and vanishing
twisted A-hat genus which, for every prime power `p ^ n` dividing the order of the Monster,
carries a faithful smooth action of a group of order exactly `p ^ n`, and, for every prime `p`
dividing the order of the Monster, a smooth non-identity self-map of period `p`. -/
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
    (∀ p n : ℕ, p.Prime → p ^ n ∣ monsterOrder →
      ∃ (H : Type) (_ : Group H) (_ : MulAction H M),
        Nat.card H = p ^ n ∧ FaithfulSMul H M ∧
        ∀ h : H, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : M => h • q)) ∧
    (∀ p : ℕ, p.Prime → p ∣ monsterOrder →
      ∃ g : M → M, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ g ≠ id ∧ g^[p] = id)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The three bullets in the English agree with `Result`. The title and the closing remarks don't. The title calls M a "Monster-symmetric string manifold", but `Result` never says any group of Monster order acts on M. It only gives groups of prime-power order and maps of period p, and these can come from different, unrelated actions. The line "Same string structure… as in the hypothesis" assumes a link to the hypothesis that `Result` doesn't state. The "Why the hypothesis is needed" section also claims, without support, that no string 24-manifold with Â = 1 is known to have any such symmetry. Since the English claims more than `Result` says, MATCH is NO.
- **FROM_WILD.** `Result` is a direct special case of `Hypothesis`. It keeps the manifold and genus data unchanged. It restricts the Monster action to Sylow subgroups (Sylow's theorem) and to cyclic subgroups of prime order (Cauchy's theorem). Faithfulness and smoothness carry over to subgroups automatically. The only thing borrowed from the wild part is "a group of order |M| acts faithfully", and the step from there is textbook group theory. This is exactly the "special case / trivial use" of the hypothesis that the rules say to reject. The argument says nothing new about the Monster, moonshine, or the geometry of M. It is a weaker existence statement with the Monster's name removed. One more point weakens the theorem: `Result` doesn't require that a single action contains all these subgroups. So the prime-power claims are separate conditions and lose even the structure that comes from the Monster.
- **Novelty searches.** I searched for "Hirzebruch prize question 24-dimensional string manifold Â=1 finite group actions Monster Sylow". The results confirm that the manifold exists (Mahowald–Hopkins; Milivojević's rational construction; Devalapurkar, arXiv 1911.10534) and that the Monster-action part is still open (Han–Huang). Nothing discusses Sylow subgroups or periodic maps on these manifolds, so the result is not found. But it is uninteresting, not new.
- **Verdict.** Not worth keeping: it is a trivial weakening of the hypothesis, and the English oversells it.

Sources:
- [Milivojević, rational Hirzebruch manifold](https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf)
- [The Ando-Hopkins-Rezk orientation is surjective (arXiv 1911.10534)](https://arxiv.org/pdf/1911.10534)
- [Han–Huang, On characteristic numbers of 24 dimensional String manifolds (arXiv 2103.11413)](https://arxiv.org/pdf/2103.11413)
- [ar5iv 2103.11413](https://ar5iv.arxiv.org/html/2103.11413)
- [PJM v328 n2 p05](https://msp.org/pjm/2024/328-2/pjm-v328-n2-p05-p.pdf)
