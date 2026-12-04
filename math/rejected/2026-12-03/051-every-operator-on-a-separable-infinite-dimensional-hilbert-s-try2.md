# Every operator on a separable infinite-dimensional Hilbert space has a two-step chain of closed invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [051-every-operator-on-a-separable-infinite-dimensional-hilbert-s-try2.lean](051-every-operator-on-a-separable-infinite-dimensional-hilbert-s-try2.lean)

## Result

Let H be a separable, infinite-dimensional complex Hilbert space and T a bounded operator on H. Then there are closed T-invariant subspaces V and W with

  {0} ≠ V ⊊ W ≠ H.

So T has a block upper triangular 3×3 form with respect to H = V ⊕ (W ⊖ V) ⊕ W^⊥, and all three blocks are nonzero. That is two steps of triangularization, not just one. The hypothesis only gives one invariant subspace for each operator. The point of the result is that a single subspace can always be refined into a strict chain of two. The proof uses the hypothesis a second time, on a different operator acting on a different Hilbert space.

## How it follows from the hypothesis

1. **Restriction lemma (`restrict_step`).** Let K be a closed, infinite-dimensional subspace of H and S an operator with S(K) ⊆ K. Then K is a complete, separable, infinite-dimensional complex Hilbert space, and S restricts to a bounded operator S' on K. Apply the hypothesis to S' and get a closed subspace V' of K with V' ≠ {0}, V' ≠ K and S'(V') ⊆ V'. Its image U in H is closed, because a closed subset of a closed subspace is closed. U is nonzero, U ⊊ K, and S(U) ⊆ U.
2. **Apply the hypothesis to T.** This gives a closed T-invariant V with {0} ≠ V ≠ H.
3. **Case 1: V is infinite-dimensional.** Apply step 1 with K = V and S = T. This gives U with {0} ≠ U ⊊ V. The chain is U ⊊ V.
4. **Case 2: V is finite-dimensional.** Then V^⊥ is infinite-dimensional, because otherwise H = V ⊕ V^⊥ would be finite-dimensional. V^⊥ is closed and invariant under the adjoint T*, since ⟨u, T*x⟩ = ⟨Tu, x⟩ = 0 for u ∈ V and x ∈ V^⊥. Apply step 1 with K = V^⊥ and S = T*. This gives a closed T*-invariant U with {0} ≠ U ⊊ V^⊥.
5. **Back to T.** Take W = U^⊥. It is closed and T-invariant, because ⟨u, Tx⟩ = ⟨T*u, x⟩ = 0 for u ∈ U and x ∈ W. W contains V because U ⊆ V^⊥. If V = W, then V^⊥ = U^⊥⊥ = U, since U is closed. That contradicts U ⊊ V^⊥, so V ⊊ W. If W = H, then U = U^⊥⊥ = H^⊥ = {0}, which is a contradiction, so W ≠ H. The chain is V ⊊ W.
6. **Converse (`reverse`).** If such a chain exists, V itself is a nontrivial closed invariant subspace, so the Result also gives back the hypothesis.

## Why the hypothesis is needed

The Result contains the hypothesis: V is a closed T-invariant subspace with {0} ≠ V ⊊ W ⊆ H, and `reverse` proves this formally. So proving the Result without the hypothesis would solve the invariant subspace problem for Hilbert spaces, which is open.

The proof also needs the hypothesis twice. The second use is on an operator built from the first answer: either the restriction of T to V, or the restriction of T* to V^⊥. No known general argument refines an arbitrary invariant subspace into a longer chain. Adjoints and orthogonal complements are what let a finite-dimensional first answer be pushed into a strictly larger proper subspace.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space has
a strict two-step chain `{0} ≠ V < W ≠ H` of closed invariant subspaces. -/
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
- **Match.** The English claim and Result say the same thing: closed T-invariant V and W with {0} ≠ V ⊊ W ≠ H. The 3×3 block-triangular reading, with all three blocks nonzero, is just a restatement of the same chain. The English does not claim anything beyond Result.
- **From the wild part: no.** Result is logically equivalent to Hypothesis. The `reverse` lemma gets Hypothesis back from Result just by forgetting W. The forward direction uses the hypothesis twice, but the second use is routine: either restrict T to V, or pass to T* acting on V^⊥. This is the standard restrict-or-take-adjoint step in the Radjavi–Rosenthal Triangularization Lemma. That lemma says that if every operator in a class closed under the right restrictions and quotients has a nontrivial invariant subspace, then every such operator is triangularizable, meaning it has a maximal chain of invariant subspaces. A two-step chain is a trivial special case of that. So Result is the hypothesis restated, with no new content. Calling it "two steps of triangularization instead of one" overstates it, because any proof of the invariant subspace problem would give full triangularization almost immediately.
- **Novelty: known.** It is folklore and textbook material: Radjavi & Rosenthal, *Invariant Subspaces* (1973, Dover 2003), and *Simultaneous Triangularization* (Triangularization Lemma). I found no paper that states this exact two-step version, which fits it being too trivial to publish on its own.
- **Verdict:** Not worth keeping. It is a restatement of the hypothesis it starts from.

Sources:
- [Infinite-Dimensional Triangularizable Algebras (arXiv 1803.07214)](https://arxiv.org/pdf/1803.07214)
- [Invariant subspaces for operator semigroups with commutators of rank at most one (arXiv 0903.5412)](https://arxiv.org/pdf/0903.5412)
- [Rosenthal, Some recent results on invariant subspaces](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/08EB255458461300D57680DD3A29D5AF/S0008439500062743a.pdf/some-recent-results-on-invariant-subspaces.pdf)
- [From Local to Global Triangularization](https://www.academia.edu/80689369/From_Local_to_Global_Triangularization)
- [Springer: Radjavi–Rosenthal](https://link.springer.com/978-0-387-98466-7)
- [Wikipedia: Invariant subspace](https://Www.wikipedia.org/wiki/Invariant_subspace)
