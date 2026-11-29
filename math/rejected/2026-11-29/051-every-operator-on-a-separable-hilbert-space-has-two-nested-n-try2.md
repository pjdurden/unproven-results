# Every operator on a separable Hilbert space has two nested nontrivial closed invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [051-every-operator-on-a-separable-hilbert-space-has-two-nested-n-try2.lean](051-every-operator-on-a-separable-hilbert-space-has-two-nested-n-try2.lean)

## Result
Let H be a separable, infinite-dimensional complex Hilbert space and T a bounded operator on H. Then there are closed T-invariant subspaces V and W with {0} ≠ V, V strictly contained in W, and W ≠ H. So the closed invariant subspaces of T include a chain {0} < V < W < H with two members strictly between {0} and H. This gives two steps of triangularization instead of one.

## How it follows from the hypothesis
1. **Restriction lemma.** Let V be a closed, T-invariant, infinite-dimensional subspace. With the inner product it inherits, V is a complete, separable, infinite-dimensional complex Hilbert space. Restricting T to V gives a bounded operator S on V. Applying the hypothesis to (V, S) gives a closed S-invariant subspace W of V that is neither {0} nor V. Its image U in H is closed, because the inclusion of a closed subspace is a closed map. U is nonzero, strictly smaller than V, and T-invariant. So there is a closed T-invariant U with {0} < U < V.
2. **Adjoint lemmas.** If K is T-invariant, its orthogonal complement is T*-invariant. If K is T*-invariant, its orthogonal complement is T-invariant. Both follow from ⟪u, T*x⟫ = ⟪Tu, x⟫.
3. Apply the hypothesis to T on H. This gives a closed invariant V with {0} ≠ V ≠ H.
4. **Case V infinite-dimensional.** Step 1 gives U with {0} < U < V. Take the chain U < V.
5. **Case V finite-dimensional.** Then V is complete and V + V⊥ = H. Because H is infinite-dimensional, V⊥ must be infinite-dimensional. V⊥ is closed and, by step 2, T*-invariant. Applying step 1 to T* gives a closed T*-invariant U with {0} < U < V⊥.
6. Set W = U⊥. W is closed and, by step 2, T-invariant. From U ≤ V⊥ we get V ≤ V⊥⊥ ≤ U⊥. If V = U⊥, then V⊥ = U⊥⊥ = closure(U) = U, which contradicts U < V⊥. So V < W. W ≠ H because U ≠ {0}, so U⊥ ≠ H. The chain is V < W.

## Why the hypothesis is needed
The Result immediately implies the Hypothesis, because the smaller subspace V is already a nontrivial closed invariant subspace. This is the `reverse` theorem. So proving the Result without the hypothesis would solve the invariant subspace problem, which is open. The proof uses the hypothesis twice: first on H, then on a different Hilbert space. That second space is either an infinite-dimensional invariant subspace or an orthogonal complement under the adjoint. The second use is what gives the extra step in the chain. It cannot be replaced by a classical argument, because the space it is applied to is again separable and infinite-dimensional.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
has two strictly nested closed invariant subspaces `⊥ < V < W < ⊤`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V W : Submodule ℂ H,
        IsClosed (V : Set H) ∧ IsClosed (W : Set H) ∧ V ≠ ⊥ ∧ V < W ∧ W ≠ ⊤ ∧
        (∀ x ∈ V, T x ∈ V) ∧ (∀ x ∈ W, T x ∈ W)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says exactly what the Lean `Result` says. Both subspaces are closed and T-invariant, with ⊥ ≠ V, V < W and W ≠ ⊤. That is a chain of length two strictly between {0} and H, and the English claims nothing more.
- **Not from the wild part.** `Result` implies `Hypothesis` straight away (just take V). The proof also shows `Hypothesis` implies `Result`. So `Result` is equivalent to the hypothesis: a slightly stronger-looking restatement, not a new consequence. The argument from the hypothesis is routine:
  - restrict T to a closed invariant subspace, which is still a separable infinite-dimensional Hilbert space;
  - or pass to the adjoint and take an orthogonal complement.
  
  Using the hypothesis a second time on a smaller space is the standard way to iterate it. All the difficulty sits in the hypothesis, and nothing beyond it is added. Under the brief's rule, a restatement or near-equivalent counts as NO.
- **Already known.** The Radjavi–Rosenthal Triangularization Lemma says that if every operator in a class closed under restriction and quotient has a nontrivial invariant subspace, then every operator in that class has a maximal chain of invariant subspaces. Applying that to single operators is my own inference; the search found no source that states it in those words. If that inference holds, a positive answer to the invariant subspace problem already gives full triangularization: a maximal nest of invariant subspaces with gaps of dimension at most one. A two-step chain is a much weaker special case of that. The search found no source that states the two-step version itself, but it is a weak case of this folklore.
- **Status of the hypothesis.** It is still open. Enflo's 2023 preprint (arXiv 2305.15442) has not been accepted. A conditional result that is equivalent to an open problem is not worth keeping.
- **Recommendation:** discard.
- **Search:** "invariant subspace problem positive answer implies maximal nest every operator triangularizable Radjavi Rosenthal".

Sources:
- [Infinite-Dimensional Triangularizable Algebras (arXiv 1803.07214)](https://arxiv.org/pdf/1803.07214)
- [From Local to Global Triangularization](https://www.academia.edu/80689369/From_Local_to_Global_Triangularization)
- [Invariant subspaces for operator semigroups with commutators of rank at most one (arXiv 0903.5412)](https://arxiv.org/pdf/0903.5412)
- [Rosenthal, Some recent results on invariant subspaces](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/08EB255458461300D57680DD3A29D5AF/S0008439500062743a.pdf/some-recent-results-on-invariant-subspaces.pdf)
- [Radjavi–Rosenthal, Invariant Subspaces (Springer)](https://link.springer.com/978-0-387-98466-7)
