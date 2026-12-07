# Every operator on separable infinite-dimensional Hilbert space has two nested nontrivial closed invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [051-every-operator-on-separable-infinite-dimensional-hilbert-spa-try2.lean](051-every-operator-on-separable-infinite-dimensional-hilbert-spa-try2.lean)

## Result
Let H be a separable, infinite-dimensional complex Hilbert space and T a bounded operator on H. Then there are closed T-invariant subspaces V and W with

0 ⊊ V ⊊ W ⊊ H.

So T has a chain of two steps of triangularization, not just one: it has a 3×3 block upper-triangular form in which every diagonal block is nonzero.

## How it follows from the hypothesis
1. **Restriction lemma (`down`).** Suppose K is a closed, infinite-dimensional subspace of H that is invariant under some operator S. Then K is a complete space. It is also separable, because every subset of a separable metric space is separable. Restricting S to K and co-restricting it back into K gives a bounded operator S' on K. The hypothesis, applied to the space K, gives a closed subspace V' of K with 0 ≠ V' ≠ K that is invariant under S'. Its image W in H is closed, because K is closed in H and the inclusion of K is a closed map. W is S-invariant and satisfies 0 ⊊ W ⊊ K.
2. Apply the hypothesis to T on H. This gives a closed T-invariant subspace V with 0 ≠ V ≠ H.
3. **Case: V is infinite-dimensional.** Apply step 1 to K = V and S = T. This gives 0 ⊊ W ⊊ V ⊊ H with both subspaces closed and T-invariant.
4. **Case: V is finite-dimensional.** Since V ⊔ V^⊥ = H and H is infinite-dimensional, V^⊥ must be infinite-dimensional. V^⊥ is closed. It is invariant under the adjoint T*, because ⟪v, T*x⟫ = ⟪Tv, x⟫ = 0 for v ∈ V and x ∈ V^⊥.
5. Apply step 1 to K = V^⊥ and S = T*. This gives a closed T*-invariant U with 0 ⊊ U ⊊ V^⊥.
6. Take U^⊥ as the outer subspace:
   - U^⊥ is closed.
   - U^⊥ is T-invariant, because ⟪u, Tx⟫ = ⟪T*u, x⟫ = 0.
   - V ⊆ V^⊥⊥ ⊆ U^⊥.
   - V ≠ U^⊥. Otherwise V^⊥ = U^⊥⊥ = U, which contradicts U ⊊ V^⊥.
   - U^⊥ ≠ H. Otherwise U = U^⊥⊥ = H^⊥ = 0.

   This gives the chain 0 ⊊ V ⊊ U^⊥ ⊊ H.

## Why the hypothesis is needed
The result gives the outer subspace W as a nontrivial closed invariant subspace of T. So proving the result outright would settle the invariant subspace problem for Hilbert space. That problem is open: Enflo's 2023 preprint has not been accepted, and arXiv:2411.19409 claims to refute it.

The direction worked out here is a strengthening, not a restatement. A single nontrivial invariant subspace can be finite-dimensional, so you cannot just restrict T to it and repeat. The proof applies the hypothesis twice, to two different operators on two different Hilbert spaces: either T restricted to V, or the adjoint T* restricted to V^⊥. It then uses the duality between T-invariant and T*-invariant subspaces to rebuild the chain in H.

The converse direction (Result implies Hypothesis) is immediate, so the two statements are logically equivalent.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space has
two strictly nested closed invariant subspaces `0 < V < W < H`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V W : Submodule ℂ H,
        IsClosed (V : Set H) ∧ IsClosed (W : Set H) ∧
        ⊥ < V ∧ V < W ∧ W < ⊤ ∧
        (∀ x ∈ V, T x ∈ V) ∧ (∀ x ∈ W, T x ∈ W)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says there are closed T-invariant subspaces with 0 ⊊ V ⊊ W ⊊ H on a separable, infinite-dimensional complex Hilbert space. That is exactly what `Result` says. The 3×3 block-triangular comment is just a restatement of the same thing.
- **From wild: no.** As the write-up itself admits, `Result` is logically equivalent to `Hypothesis`. The converse is trivial: W is a nontrivial invariant subspace. So the result is a restatement of the invariant subspace problem (ISP), not something new that follows from it. The argument from the hypothesis to the result is routine folklore. You either apply the hypothesis again inside an infinite-dimensional invariant subspace, or you use the standard duality between T-invariant and T\*-invariant subspaces (orthogonal complements). Getting a second step from "one invariant subspace for every operator" is a weak special case of the standard Triangularization Lemma (Radjavi–Rosenthal). That lemma says: if every operator in a class closed under restricting to and compressing onto invariant subspaces has a nontrivial invariant subspace, then every operator in the class has a maximal chain of invariant subspaces. That gives a whole maximal nest, which is far stronger than a chain of length 2. The hypothesis is used, but the conclusion is nothing beyond the hypothesis itself. Not worth keeping.
- **Novelty: known.** The step from "ISP holds for a class" to "the class is triangularizable" is a textbook lemma: Radjavi & Rosenthal, *Invariant Subspaces* / *Simultaneous Triangularization*, the Triangularization Lemma. Drnovšek's paper states it directly: "If every collection … satisfying 𝒫 has a non-trivial invariant subspace, then every collection satisfying 𝒫 is triangularizable." The background on maximal nests goes back to Ringrose. My search did not find this exact two-step corollary stated separately, which is expected because it is a trivial case of the lemma.
- Search: "invariant subspace problem positive solution implies every operator triangularizable maximal nest Ringrose". Sources:
  - [Drnovšek, Comment. Math. Univ. Carolin. 42 (2001)](https://www.dml.cz/bitstream/handle/10338.dmlcz/119264/CommentatMathUnivCarolRetro_42-2001-3_8.pdf)
  - [arXiv:0903.5412](https://arxiv.org/pdf/0903.5412)
  - [Infinite-dimensional triangularizable algebras, arXiv:1803.07214](https://ar5iv.arxiv.org/html/1803.07214)
  - [Elementary chains of invariant subspaces, Canad. J. Math.](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/elementary-chains-of-invariant-subspaces-of-a-banach-space/F7772EBC3FA24838263C59A50FEB02B9)
  - [From Local to Global Triangularization](https://www.academia.edu/80689369/From_Local_to_Global_Triangularization)
