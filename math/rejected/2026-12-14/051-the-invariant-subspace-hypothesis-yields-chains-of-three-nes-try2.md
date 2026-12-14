# The invariant subspace hypothesis yields chains of three nested closed invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [051-the-invariant-subspace-hypothesis-yields-chains-of-three-nes-try2.lean](051-the-invariant-subspace-hypothesis-yields-chains-of-three-nes-try2.lean)

## Result

Let H be a separable, infinite-dimensional complex Hilbert space and let T be a bounded operator on H. Then there are closed subspaces W and V with

0 ⊊ W ⊊ V ⊊ H

such that T maps W into W and V into V. So every operator has at least two steps of triangularization, not just one. Each step is a proper closed invariant subspace inside the previous one.

## How it follows from the hypothesis

1. **Adjoint swaps sides.** Suppose a closed subspace K is invariant under an operator S. Then its orthogonal complement Kᗮ is invariant under the adjoint S†. The reason is that for u ∈ K and x ∈ Kᗮ we have ⟪u, S†x⟫ = ⟪Su, x⟫ = 0. (`adj_inv`)
2. **Descent lemma.** Let K be a closed, infinite-dimensional subspace that is invariant under S. Then K is itself a separable, infinite-dimensional complex Hilbert space: it is complete because it is closed, and separable because it is a subspace of a separable metric space. Restricting S gives a bounded operator S' on K. Applying the hypothesis to S' on K gives a nontrivial closed S'-invariant subspace W' of K. Its image W in H is closed (K embeds in H as a closed embedding) and nonzero. W is strictly smaller than K because W' ≠ K, and W is S-invariant. (`descend`)
3. Apply the hypothesis to T on H. This gives a closed V₀ with 0 ≠ V₀ ≠ H that is invariant under T.
4. V₀ and V₀ᗮ cannot both be finite-dimensional, because V₀ ⊔ V₀ᗮ = H and H is infinite-dimensional.
5. **Case V₀ infinite-dimensional.** Apply step 2 to T on V₀. This gives W with 0 ⊊ W ⊊ V₀ ⊊ H.
6. **Case V₀ᗮ infinite-dimensional.**
   - By step 1, V₀ᗮ is closed and T†-invariant.
   - Apply step 2 to T† on V₀ᗮ. This gives a closed U with 0 ⊊ U ⊊ V₀ᗮ that is invariant under T†.
   - By step 1 again, and since T†† = T, the space Uᗮ is invariant under T.
   - V₀ ⊆ V₀ᗮᗮ ⊆ Uᗮ.
   - Uᗮ ≠ V₀: otherwise U = Uᗮᗮ = V₀ᗮ.
   - Uᗮ ≠ H: otherwise U = Uᗮᗮ = 0.
   - So the chain is 0 ⊊ V₀ ⊊ Uᗮ ⊊ H.

## Why the hypothesis is needed

The Result gives back the Hypothesis at once by keeping only the middle subspace V (`reverse` below). So any proof of the Result without the Hypothesis would solve the invariant subspace problem for Hilbert space, which is open.

Getting from the Hypothesis to the Result is more than renaming. The hypothesis has to be used twice. The second use is on a different Hilbert space: either the invariant subspace itself, or its orthogonal complement with the adjoint operator. Which one depends on which side is infinite-dimensional, and the orthogonal-complement case goes through double orthogonal complements.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
has a chain `0 < W < V < H` of closed invariant subspaces. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ W V : Submodule ℂ H,
        IsClosed (W : Set H) ∧ IsClosed (V : Set H) ∧
        ⊥ < W ∧ W < V ∧ V < ⊤ ∧
        (∀ x ∈ W, T x ∈ W) ∧ (∀ x ∈ V, T x ∈ V)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`: closed, T-invariant subspaces W and V with 0 ⊊ W ⊊ V ⊊ H, on a separable, infinite-dimensional complex Hilbert space. It claims nothing more.
- **Not from the wild part.** `Result` is equivalent to `Hypothesis`. Keeping only V gives the hypothesis back, and the writeup admits this. So it is a restatement of the invariant subspace problem, not a consequence of it. The argument is a standard reduction: apply the hypothesis again to the restriction of T to an invariant subspace, or to T* on the orthogonal complement. This step is routine in operator theory. The hypothesis is used, but only to repeat what it already says one level down. The "uses the hypothesis twice" framing is decoration. By the rule against restatements, the answer is NO.
- **Known, and weaker than what is known.** It is folklore that a positive answer to the problem gives much more than a chain of length 3. A Zorn's lemma argument over chains of invariant subspaces gives a maximal nest. The hypothesis applied to each gap shows every gap is one-dimensional, so T is triangular with respect to a maximal nest. The known result already contains invariant chains of every finite length, and the claimed result is a small special case of it. Ringrose's theory of nests and nest algebras is the standard setting for this.
- Searched for: "invariant subspace problem positive answer implies every operator has maximal nest invariant subspaces triangularizable Zorn". One hit, arXiv:1902.09989, has a lemma stating that a positive answer to the problem gives an upper-triangular form with respect to a maximal nest, proved by Zorn's lemma.
- Verdict: not worth keeping.

Sources:
- [Hereditarily antisymmetric operator algebras (arXiv:1902.09989)](https://arxiv.org/pdf/1902.09989)
- [Infinite-Dimensional Triangularizable Algebras (arXiv:1803.07214)](https://arxiv.org/pdf/1803.07214)
- [Invariant subspace problem – Wikipedia](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
