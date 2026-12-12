# The invariant subspace hypothesis gives every operator a nested pair of nontrivial invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [051-the-invariant-subspace-hypothesis-gives-every-operator-a-nes-try2.lean](051-the-invariant-subspace-hypothesis-gives-every-operator-a-nes-try2.lean)

## Result
Let T be any bounded operator on a separable infinite-dimensional complex Hilbert space H. Then there are two closed subspaces V and W, both invariant under T, with

{0} ⊊ V ⊊ W ⊊ H.

So the lattice of closed invariant subspaces of T always holds a strict chain of length 4 (counting {0} and H), not just one point between {0} and H. In matrix terms, T can be written in block upper-triangular form with three nonzero diagonal blocks, not just two.

## How it follows from the hypothesis
1. **Restriction lemma (`sub_inv`).** Let S be an operator on H and let U be a closed, infinite-dimensional subspace with S(U) ⊆ U. Then U is a complete, separable, infinite-dimensional complex inner product space. Separability passes to subspaces of separable metric spaces. Restrict S to U and apply the hypothesis to this restricted operator on U. This gives a closed S-invariant subspace V' of U with {0} ≠ V' ≠ U. Its image in H is closed, because U is closed in H. It is nonzero and strictly smaller than U, because the inclusion is injective, and it is invariant under S.
2. **Dimension split (`inf_or`).** Let V be any subspace of H. If V and V^⊥ were both finite-dimensional, then V ⊔ V^⊥ would be finite-dimensional and so complete. Its orthogonal complement is {0}: a vector orthogonal to both V and V^⊥ lies in V^⊥ ∩ V^⊥⊥, so it is orthogonal to itself. So V ⊔ V^⊥ = H, and H would be finite-dimensional. Hence V or V^⊥ is infinite-dimensional.
3. **First subspace.** The hypothesis gives a closed T-invariant subspace V with {0} ≠ V ≠ H.
4. **Case V is infinite-dimensional.** Apply step 1 to T and U = V. This gives a closed T-invariant W with {0} ⊊ W ⊊ V, so the chain is {0} ⊊ W ⊊ V ⊊ H.
5. **Case V^⊥ is infinite-dimensional.** Since V is T-invariant, V^⊥ is invariant under the adjoint T*, because ⟨u, T*x⟩ = ⟨Tu, x⟩ = 0. Apply step 1 to T* and the closed subspace V^⊥. This gives a closed T*-invariant W with {0} ⊊ W ⊊ V^⊥. Then:
   - W^⊥ is closed and T-invariant, because ⟨w, Tx⟩ = ⟨T*w, x⟩ = 0.
   - V = V^⊥⊥ ⊆ W^⊥. If they were equal, then W = W^⊥⊥ = V^⊥, which is false.
   - W^⊥ ≠ H, because a nonzero w ∈ W lying in W^⊥ would be orthogonal to itself.

   So the chain is {0} ⊊ V ⊊ W^⊥ ⊊ H.

## Why the hypothesis is needed
The hypothesis is used twice. It produces the first subspace, and then it is applied again to a different operator on a different Hilbert space: either T restricted to V, or the adjoint T* restricted to V^⊥. Without it, no general method is known for producing even one nontrivial closed invariant subspace for every operator, let alone two nested ones. The Result also immediately gives a nontrivial closed invariant subspace (take V), so proving it outright would settle the invariant subspace problem for Hilbert space. That problem is still listed as open.

The new content is that the hypothesis improves itself. A single nontrivial invariant subspace can always be refined to a nested pair. This uses three facts: subspaces of H and their orthogonal complements are again separable Hilbert spaces, invariance passes to the adjoint on orthogonal complements, and closed subspaces satisfy V^⊥⊥ = V.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space has
two nested closed invariant subspaces `{0} < V < W < H`. -/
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
- **Match.** The English says what the Lean Result says, and nothing extra: closed invariant subspaces V and W with {0} < V < W < H, for every T on a separable infinite-dimensional complex Hilbert space. The "block upper-triangular with three nonzero diagonal blocks" remark is just a restatement of that chain.
- **Not from the wild part.** The Result is equivalent to the Hypothesis, so it is a restatement, not a consequence.
  - The Result trivially implies the Hypothesis: take V.
  - The Lean proof shows the Hypothesis implies the Result.
  - The proof itself is routine bookkeeping. You apply the hypothesis a second time, either to T restricted to an infinite-dimensional invariant V, or to T* restricted to V^⊥, then use V^⊥⊥ = V.
  - Calling this "self-improvement" is misleading. A conditional result that is logically equivalent to its hypothesis adds no content. It also gives no new route to the open problem, because proving the Result is exactly as hard as proving the Hypothesis.
- **Known.** Standard operator-theory texts already go much further, and it is routine folklore. If every operator on every separable infinite-dimensional Hilbert space has a nontrivial invariant subspace, then Zorn's lemma gives a maximal chain of invariant subspaces. That chain is a maximal nest, and T is triangular with respect to it, in the Ringrose sense. A length-4 chain is a weak special case of that full triangularization. The search found this forward implication stated in the standard triangularization material. The paper "Infinite-Dimensional Triangularization" (arXiv 1608.08282) covers the general framework, and the Hadwin paper in the Houston J. Math. is a related reference. I don't have an exact textbook page number. The hypothesis entry's own line "If true: every operator would admit at least one step of triangularization [conditional result known]" already points at this.
- Searched: "invariant subspace problem equivalent every operator triangularizable maximal nest Hilbert space if every operator has invariant subspace".
- **Verdict: don't keep.** The Result is equivalent to the Hypothesis, the argument is routine, and a stronger version (full triangularization) is textbook-level.

Sources:
- [Invariant subspace problem (Wikipedia)](https://en.wikipedia.com/wiki/Invariant_subspace_problem)
- [Infinite-Dimensional Triangularization (arXiv 1608.08282)](https://arxiv.org/pdf/1608.08282)
- [Infinite-Dimensional Triangularizable Algebras (arXiv 1803.07214)](https://arxiv.org/pdf/1803.07214)
- [Hadwin, Houston J. Math 17(4)](https://www.math.uh.edu/~hjm/v017n4/0581HADWIN.pdf)
- [Enflo preprint (arXiv 2305.15442)](https://arxiv.org/pdf/2305.15442.pdf)
