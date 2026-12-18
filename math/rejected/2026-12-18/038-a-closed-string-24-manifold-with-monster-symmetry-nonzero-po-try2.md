# A closed string 24-manifold with Monster symmetry, nonzero Pontryagin curvature, and tangent-twisted Dirac index different from 24 times its Â-genus

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [038-a-closed-string-24-manifold-with-monster-symmetry-nonzero-po-try2.lean](038-a-closed-string-24-manifold-with-monster-symmetry-nonzero-po-try2.lean)

## Result
There is a compact, connected, Hausdorff smooth 24-manifold M with the following properties:
- M is string.
- A finite simple group of Monster order acts on M faithfully by smooth maps.
- M has a smooth injective map into some Euclidean space ℝ^N, together with an oriented orthonormal frame v.

For this embedding and frame:
1. Some Chern–Weil Pontryagin power-sum form `∑ xᵢ^{2k}` (with 1 ≤ k ≤ 6) is nonzero at some point. So M is not Pontryagin-flat.
2. As a consequence, the curvature `P dP ∧ dP P` of the induced Levi-Civita connection is nonzero at some point.
3. The Â-genus twisted by T_ℂM is not 24 times the untwisted Â-genus. So T_ℂM does not pair with the Dirac class the way the trivial bundle of rank 24 would. In particular, TM is not stably trivial in the sense this pairing detects.

## How it follows from the hypothesis
1. **The top coefficient of 1 is zero.** The top-degree coefficient of the unit form is 0. `topCoeff 1 = topFamily 0 0`, and `topFamily 0` is the zero alternating map because 0 ≠ 24.
2. **Pontryagin-flat at a point gives Â-form 1 there.** Suppose every power-sum form `powerSumForm f v p k` (1 ≤ k ≤ 6) vanishes at p. Then the log Â form vanishes at p. So the Â form at p is `∑_{n<7} (1/n!) 0^n = 1`.
3. **Pontryagin-flat everywhere gives Â-genus 0.** If this holds at every point, the integrand `topCoeff (ahatForm f v p)` is identically 0, so the Â-genus integral is 0.
4. **This contradicts Â = 1.** The hypothesis gives Â-genus 1, so some power-sum form is nonzero somewhere.
5. **Curvature is nonzero somewhere.** If the curvature vanished at every point, every power `curv^{2k}` with k ≥ 1 would be 0, so every power-sum form would vanish. That contradicts step 4.
6. **The twisted genus is not 24 times Â.** The twisted genus is 0 while 24·Â = 24, so the two differ.
7. **The rest carries over.** The string structure, the embedding, the oriented frame and the faithful smooth Monster-order action come directly from the hypothesis.

## Why the hypothesis is needed
Taken alone, each feature is easy:
- Monster actions on closed manifolds are known: for example, through a faithful action on a Riemann surface, crossed with a torus.
- Non-flat embeddings are known.

What the Result asks for is all of them on one manifold, with the same symmetry: a faithful smooth Monster action on a string 24-manifold that has nonvanishing Chern–Weil Pontryagin forms and a twisted Dirac index that differs from 24 times its Â-genus. The argument gets the non-flatness and the index inequality from Â(M) = 1 and Â(M, T_ℂM) = 0. These are exactly the conditions on the manifold whose Monster symmetry is the open part of the claim.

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
      ahatGenusTwisted f v ≠ 24 * ahatGenus f v ∧
      (∃ p : M, ∃ k ∈ Finset.Icc 1 6, powerSumForm f v p k ≠ 0) ∧
      (∃ p : M, curv f v p ≠ 0)) ∧
    ∃ (G : Type) (_ : Group G) (_ : MulAction G M),
      IsMonster G ∧ FaithfulSMul G M ∧
      ∀ g : G, ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => g • p)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The three numbered conclusions do match the Lean `Result`: a nonzero `powerSumForm` somewhere, a nonzero `curv` somewhere, and `ahatGenusTwisted ≠ 24·ahatGenus`. The English still claims more than the Lean does:
  - "TM is not stably trivial in the sense this pairing detects" is an interpretation, not something `Result` states.
  - The section "Why the hypothesis is needed" makes a mathematical claim that is false (see below).
  - The title promises "Monster symmetry", but `IsMonster` only asks for a finite simple group of Monster order. That gap is in the hypothesis too, so it is not new here.
- **From the wild part: no. The Result is a weakening of the Hypothesis.**
  - Â = 1 and twisted Â = 0 give twisted ≠ 24·Â (0 ≠ 24) immediately.
  - Â = 1 rules out Pontryagin-flatness, and a nonzero power-sum form rules out flat curvature. Both are degree-counting facts.
  - The Monster-order action, string structure, embedding and frame are copied over unchanged.
  - So the hypothesis is used only by discarding information. The one hard part, the Monster action, is not used at all. It is simply restated.
- **Worse, `Result` seems provable without the hypothesis.** This contradicts the "Why the hypothesis is needed" section. A sketch:
  - The Monster M is finitely generated (by 2 elements), so it is a quotient of some surface group π₁(Σ_h). The resulting G-cover Σ′ → Σ_h carries a free smooth M-action.
  - Then Z = Σ′ × T²² is stably parallelizable, hence string, and the Monster acts freely and faithfully on it.
  - Take X, a string 24-manifold with Â = 1 and Â(X, T) = 0. Its existence is known (Mahowald–Hopkins; surjectivity of the Ando–Hopkins–Rezk orientation).
  - Form the equivariant connected sum of Z with |M| copies of X along a free orbit. The result is string, Â = |M| and twisted Â = 0. So the twisted genus is not 24·Â, the forms are non-flat, and the action stays faithful and smooth.
  - This rests only on known mathematics. The open question is about a *specific* manifold (Â = 1), and `Result` dropped exactly that constraint.
- **Novelty.** Hirzebruch's question and its status are well documented: the manifold is known to exist and the Monster action is open. The Result adds only routine consequences of Â = 1 and twisted Â = 0.
  - Search: "Hirzebruch prize question 24-dimensional string manifold Â-genus 1 Monster group action".
  - Sources: [Han–Huang, arXiv:2103.11413](https://arxiv.org/pdf/2103.11413), [Ando–Hopkins–Rezk surjectivity, arXiv:1911.10534](https://arxiv.org/pdf/1911.10534), [arXiv:2110.11022](https://arxiv.org/pdf/2110.11022.pdf), [NUS String24 notes](https://blog.nus.edu.sg/mathanf/files/2022/06/String24.pdf), [Milivojević talk](https://darkwing.uoregon.edu/~botvinn/Kazaras11-22.html), [PJM 2024](https://msp.org/pjm/2024/328-2/pjm-v328-n2-p05-s.pdf), [arXiv:1211.6949](https://arxiv.org/pdf/1211.6949).
- **Verdict: not worth keeping.**
