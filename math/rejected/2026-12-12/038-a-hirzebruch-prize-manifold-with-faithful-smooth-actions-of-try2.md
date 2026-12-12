# A Hirzebruch prize manifold with faithful smooth actions of groups of every prime-power order dividing |Monster|

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [038-a-hirzebruch-prize-manifold-with-faithful-smooth-actions-of-try2.lean](038-a-hirzebruch-prize-manifold-with-faithful-smooth-actions-of-try2.lean)

## Result
There is a single connected closed smooth 24-dimensional string manifold M with these properties:
- It is embedded in some Euclidean space and oriented by a frame.
- Its A-hat genus is 1 and its A-hat genus twisted by TM is 0, both computed by Chern-Weil integrals.
- For every prime p and every n with p^n dividing the order of the Monster, M carries a faithful action by diffeomorphisms of a group of order p^n.

In particular, the same prize manifold carries a smooth action of a 2-group of order 2^46 and of a 3-group of order 3^20. It also has diffeomorphisms of exact order 71, 59, 47, 41, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3 and 2.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives M with all its structure (smooth, Hausdorff, compact, connected, string, embedded and oriented with Â = 1 and Â(M,TM) = 0). It also gives a finite group G with |G| = monsterOrder acting faithfully on M by smooth maps. Keep the manifold part unchanged.
2. Fix a prime p and n with p^n | monsterOrder. Rewrite this as p^n | |G|.
3. Apply Sylow's first theorem in its strong form (Mathlib's `Sylow.exists_subgroup_card_pow_prime`). This gives a subgroup K ≤ G of order exactly p^n.
4. Restrict the action to K. K is finite as a subgroup of a finite group. The restricted action is faithful, because the inclusion K → G is injective and G acts faithfully. Each element of K acts by the same smooth map as its image in G, so it is C^∞.

## Why the hypothesis is needed
Without the hypothesis, the only available source of a 24-manifold with these invariants is the existence of Hirzebruch prize manifolds through cobordism theory (Mahowald-Hopkins). That construction comes with no symmetry.

The Result asks for a single string manifold with Â = 1 and Â(M,TM) = 0 that also carries, for example, a faithful action of a group of order 2^46 and a smooth Z/71-action. No such equivariant prize manifold is known. The usual tricks for building actions do not obviously help:
- Products with tori and surface constructions destroy the condition Â = 1, since Â is multiplicative and vanishes on tori and surfaces of positive genus.
- Free actions force Â to be divisible by the group order, by multiplicativity in coverings.
- Equivariant connected sums along free orbits change Â by multiples of the group order.

So the hard part is the coexistence of the genus conditions with large p-group symmetry, and the only source of that here is the hypothetical Monster action. Formally, too, Lean can produce neither the manifold with these Chern-Weil integrals nor the symmetry without the hypothesis.

```lean
/-- A single connected closed smooth 24-dimensional string manifold, embedded and oriented,
with A-hat genus 1 and vanishing A-hat genus twisted by the tangent bundle, which for every
prime power `p ^ n` dividing the order of the Monster carries a faithful action by smooth
maps (hence diffeomorphisms) of a group of order `p ^ n`. -/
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
    ∀ p n : ℕ, p.Prime → p ^ n ∣ monsterOrder →
      ∃ (P : Type) (_ : Group P) (_ : MulAction P M),
        Finite P ∧ Nat.card P = p ^ n ∧ FaithfulSMul P M ∧
        ∀ g : P, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g • x)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English says what Result says, and no more. The quantifier "every prime p and every n with p^n | monsterOrder" is the same in both. The "in particular" remarks hold up: a group of order p is cyclic, so a faithful action of it gives a diffeomorphism of exact order p. Smooth maps are diffeomorphisms because g⁻¹ supplies the smooth inverse. The "embedded / oriented by a frame / Chern–Weil" wording is accurate, including the caveat that the frame need not be continuous. The string, genus and frame definitions are the same in Hypothesis and Result, so how faithfully they model the real notions is a modelling question, not a mismatch.

**From the wild part: NO, for two reasons.**
1. **It's a trivial weakening.** Result is the Hypothesis with "acted on by the Monster" replaced by "acted on by subgroups of the Monster of every prime-power order." The only step is a textbook lemma: Sylow's theorem gives subgroups of every prime-power order, and a faithful action stays faithful on a subgroup. The Monster's structure is never used, only its order. This is a special case of the Hypothesis, so it doesn't count as resting on the wild part in any meaningful way.
2. **The Hypothesis now looks false.** A November 2026 preprint by Kyle Gettig, *On p-Group Actions and Index Divisibilities* (arXiv:2611.28449), claims to answer Hirzebruch's question negatively. It states there is no closed, connected 24-dimensional spin manifold with Â = 1 and Â(M; T_ℂM) = 0 that has a smooth nontrivial Monster action. A string manifold is in particular spin, so this rules out the Hypothesis directly. I read only the abstract and haven't checked the proof. If it holds, Result is derived from a false premise and says nothing.

**What's left of Result, if anything.** Result could still be true without the Monster. Gettig's method gives a mod-p condition for p-group actions with no fixed points in dimension n ≤ 2(p−1). In dimension 24 that means p ≥ 13. My reading is that such fixed-point-free actions are excluded for p ≥ 13, so any Z/13, …, Z/71 action on a prize manifold would need fixed points. No construction is known, and nobody has disproved it. But a question that open isn't settled by passing through a Monster action that may not exist. It's also worth knowing that Result has to get past this new obstruction, which the "Why the hypothesis is needed" section doesn't mention.

**Searches.**
- What I searched: one standard web search for Hirzebruch prize manifolds with finite group or Monster actions, plus a read of the Gettig abstract.
- What I didn't find: no paper builds a prize manifold with any nontrivial p-group symmetry. No paper states Result.
- Status of the question:
  - Hopkins–Mahowald (2002) showed the manifold exists without any symmetry.
  - A 2021 paper (arXiv:2110.11022) still listed the Monster part as open.
  - Gettig (2026) claims the answer is no.

Sources:
- [On p-Group Actions and Index Divisibilities (arXiv:2611.28449)](https://arxiv.org/pdf/2611.28449)
- [Elliptic genus and string cobordism at dimension 24 (arXiv:2110.11022)](https://arxiv.org/pdf/2110.11022)
- [The Ando-Hopkins-Rezk orientation is surjective (arXiv:1911.10534)](https://arxiv.org/pdf/1911.10534)
- [Mod 3 congruence and twisted signature of 24-dimensional string manifolds (arXiv:1211.6949)](https://arxiv.org/pdf/1211.6949)
- [Calculation of Hirzebruch genera for manifolds acted on by Z/p (math/9909081)](https://arxiv.org/pdf/math/9909081)
