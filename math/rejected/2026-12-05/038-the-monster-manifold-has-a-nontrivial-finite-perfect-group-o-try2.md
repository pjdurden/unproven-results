# The Monster manifold has a nontrivial finite perfect group of diffeomorphisms

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [038-the-monster-manifold-has-a-nontrivial-finite-perfect-group-o-try2.lean](038-the-monster-manifold-has-a-nontrivial-finite-perfect-group-o-try2.lean)

## Result
There is a connected closed smooth 24-dimensional string manifold M with these properties:
- M has a smooth injective map into some Euclidean space together with an oriented frame.
- Computed with that map and frame, its Â-genus is 1 and its Â-genus twisted by the tangent bundle is 0.
- Its group of diffeomorphisms contains a nontrivial finite subgroup H that is perfect: ⁅H, H⁆ = H.

So every element of H is a product of commutators of smooth diffeomorphisms of finite order. As a result, no nontrivial abelian invariant can detect H, such as an orientation character or a map to a cyclic group. In particular, H is not solvable.

## How it follows from the hypothesis
1. The hypothesis gives M with all the geometric properties. It also gives a finite simple group G of order |𝕄| that acts faithfully and smoothly on M.
2. The commutator subgroup ⁅G, G⁆ is normal in G. Since G is simple, ⁅G, G⁆ is either trivial or all of G. Suppose it were trivial. Then every element of G would commute with every other, so G would be abelian.
3. The number 2 divides |𝕄|, so by Cauchy's theorem G has an element g of order 2. In an abelian group every subgroup is normal, so ⟨g⟩ is normal. By simplicity ⟨g⟩ is either trivial or all of G. It is not trivial because g ≠ 1. It is not all of G, because then |𝕄| = 2, which is false. This contradiction shows ⁅G, G⁆ = G.
4. Let H be the image of the permutation representation G → Perm(M). H is finite because it is the image of a finite group.
5. H is nontrivial. G is simple, so it has an element g ≠ 1. By faithfulness, g moves some point of M.
6. Taking images commutes with commutators: ⁅f(G), f(G)⁆ = f(⁅G, G⁆) = f(G). So H is perfect.
7. Every element of H is the map p ↦ g • p for some g in G, and the hypothesis says these maps are smooth.

## Why the hypothesis is needed
The hard part is H. Abelian symmetry is easy to find, for example a single involution. Without the Monster action, there is no known nonabelian finite group of diffeomorphisms on any 24-dimensional string manifold with Â = 1 and twisted Â = 0.

Circle actions cannot supply such symmetries. A spin manifold with a nontrivial circle action has Â = 0, so these manifolds have no nontrivial circle action at all. A nontrivial finite perfect group of symmetries therefore has to come from a genuinely finite, nonabelian source. In this argument, it is the simplicity of the Monster together with the fact that its order is not prime that forces H to be perfect.

```lean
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
    ∃ H : Subgroup (Equiv.Perm M), Finite H ∧ H ≠ ⊥ ∧ ⁅H, H⁆ = H ∧
      ∀ σ ∈ H, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (σ : M → M)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English matches what Result says. Every element of H is smooth, and so is its inverse, which is also in H. So H really is a finite group of diffeomorphisms. The Â and twisted-Â conditions are copied word for word from the hypothesis, including the odd conventions: an injective smooth map rather than an embedding, and a frame that need not be continuous. "Not solvable" follows from "nontrivial, finite and perfect". The extra commentary is fair. Atiyah–Hirzebruch does give Â = 0 for spin manifolds with a nontrivial circle action. Also, Â is multiplicative under finite covers, so Â = 1 rules out free actions.
- **From the wild part.** NO. Result is just the hypothesis with information thrown away. "The Monster" becomes "some nontrivial finite perfect group". The only new reasoning is textbook group theory: a nonabelian simple group is perfect, and the image of a perfect group is perfect. That is a trivial weakening, so it fails the criterion. It is true that Result is not obviously provable without the hypothesis. A naive equivariant connected sum does not work, because a finite group like A5 has orbits whose sizes have gcd 2, plus constraints at fixed points. But that hardness is all inherited from the hypothesis. The deduction adds nothing, and the theorem has no content of its own beyond "the open problem, with the Monster forgotten".
- **Novelty.** I found no paper stating this exact weakening. That is expected, because nobody would publish it on its own. The literature agrees that the manifold exists (Mahowald–Hopkins; Devalapurkar shows the Ando–Hopkins–Rezk orientation is surjective) and that the Monster action is still open. I found no known nonabelian finite group action on such a manifold. Han–Huang say the geometry of their basis manifolds is still a "mystery" with respect to Hirzebruch's question.
- **Search:** "Hirzebruch prize question 24-dimensional string manifold Â=1 finite group action".
- **Sources:**
  - [arXiv 1911.10534](https://arxiv.org/pdf/1911.10534)
  - [Milivojević, rational Hirzebruch manifold](https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf)
  - [Han–Huang, arXiv 2103.11413](https://arxiv.org/pdf/2103.11413)
  - [PJM 328(2) p05](https://msp.org/pjm/2024/328-2/pjm-v328-n2-p05-p.pdf)
  - [arXiv 2110.11022](https://arxiv.org/pdf/2110.11022.pdf)
- **Verdict:** Not worth keeping. It is a decorative corollary of the hypothesis.
