# One string 24-manifold with Â = 1 carrying a faithful smooth action of a group of every prime-power order dividing |Monster|

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [038-one-string-24-manifold-with-1-carrying-a-faithful-smooth-act-try2.lean](038-one-string-24-manifold-with-1-carrying-a-faithful-smooth-act-try2.lean)

## Result
There is a single compact, connected, Hausdorff, smooth 24-dimensional string manifold M with the following properties:
- It has a smooth injective map into some Euclidean space and an oriented orthonormal frame.
- For these choices the Chern–Weil Â-genus is 1 and the Â-genus twisted by the complexified tangent bundle is 0.
- For every prime power p^k dividing the order of the Monster, M carries a faithful smooth action of a group of order exactly p^k.

So the same manifold admits, among others:
- a faithful smooth action of a 2-group of order 2^46,
- a faithful smooth action of a 3-group of order 3^20,
- a faithful smooth action of a 5-group of order 5^9,
- smooth diffeomorphisms of order 71, 59 and 47.

## How it follows from the hypothesis
1. Unpack the hypothesis. This gives M, its smooth structure, the string condition, the embedding and frame with Â = 1 and twisted Â = 0, and a group G acting on M. The action is faithful and every g is smooth. Also G is finite, simple and has order monsterOrder.
2. Fix a prime p and k with p^k dividing monsterOrder. Then p^k divides |G|. Sylow's first theorem in its strong form (`Sylow.exists_subgroup_card_pow_prime`) gives a subgroup H ≤ G of order exactly p^k.
3. Restrict the action of G to H. Each h ∈ H acts as its image in G does.
4. Faithfulness carries over. If h₁ and h₂ act the same way on M, then as elements of G they act the same way. G acts faithfully, so they are equal in G, and hence equal in H.
5. Smoothness carries over. The map x ↦ h • x is literally the map x ↦ (h : G) • x, which is smooth by hypothesis.
6. The manifold data from step 1 is kept unchanged. So one M works for every prime power at once.

## Why the hypothesis is needed
Every action in the conclusion comes from the conjectured Monster action on M. The manifold data and the genus conditions also come from the hypothesis.

Known constructions of string 24-manifolds with Â = 1 and twisted Â = 0 give no information about large finite symmetry groups. A result of this shape would need such a manifold with, for example:
- a faithful smooth action of a 2-group of order 2^46, and
- one of a 3-group of order 3^20,

and further prime-power symmetries besides. The existence of these actions is not known.

The Â = 1 condition makes this hard to get from general constructions. By Atiyah–Hirzebruch, a nontrivial smooth circle action on a closed spin manifold forces Â = 0. So these symmetries cannot come from restricting a torus action. They have to be genuinely finite, which is exactly what the Monster action supplies.

```lean
/-- One closed connected smooth string 24-manifold with Â-genus 1 and vanishing twisted
Â-genus carries, for every prime power `p ^ k` dividing the order of the Monster, a faithful
smooth action of a group of order exactly `p ^ k`. -/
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
      ∃ (P : Type) (_ : Group P) (_ : MulAction P M),
        Nat.card P = p ^ k ∧ FaithfulSMul P M ∧
        ∀ g : P, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g • x)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English claim says the same thing as Result. Result keeps the hypothesis's manifold data unchanged: string, Â = 1, twisted Â = 0, a smooth injective map into Euclidean space, and an oriented frame. It then asks, for each prime power pᵏ dividing |M|, for a faithful smooth action of some group of order exactly pᵏ. The examples listed (2⁴⁶, 3²⁰, 5⁹, and diffeomorphisms of order 71, 59 and 47) are just cases of that statement. The Atiyah–Hirzebruch remark is commentary, not a claim.
- **FROM_WILD: NO.** Result is a strictly weaker special case of Hypothesis. The derivation is: take the Monster action, take Sylow / prime-power subgroups of G, and restrict the action to them. Faithfulness and smoothness carry over automatically, so the hypothesis is used only by plugging it in. Nothing new is learned about the Monster or about moonshine. The weaker statement is still not known independently, but that only makes it a diluted copy of the same open problem, not a consequence of it. As a result it is not worth keeping.
- **Rough edges, not decisive.** "Smooth injective map" is not an embedding: nothing requires it to be an immersion. Because the frame need not be continuous, the Lean genus definitions depend on the modelling. Neither point changes the verdict.
- **NOVELTY.** I found no paper stating the Sylow-restricted version. It is too obvious a corollary for anyone to publish separately. The background is all published and agrees with the hypothesis's own status:
  - Mahowald–Hopkins proved such a manifold exists, using tmf. Milivojević gave a rational construction.
  - The Monster action is still open; Devalapurkar (arXiv:1911.10534) states it as a conjecture.

  Search: "Hirzebruch prize question 24-dimensional string manifold Monster group action finite group actions Â-genus 1".

Sources:
- [arXiv:2103.11413 (On characteristic numbers of 24-dimensional string manifolds)](https://arxiv.org/pdf/2103.11413)
- [arXiv:1911.10534 (The Ando–Hopkins–Rezk orientation is surjective)](https://arxiv.org/pdf/1911.10534)
- [arXiv:2110.11022 (Milivojević)](https://arxiv.org/pdf/2110.11022.pdf)
- [Pacific J. Math 328-2](https://msp.org/pjm/2024/328-2/pjm-v328-n2-p05-s.pdf)
- [Milivojević talk abstract](https://darkwing.uoregon.edu/~botvinn/Kazaras11-22.html)
