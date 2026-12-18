# Every Hilbert-space operator has a nested pair of nontrivial closed invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [051-every-hilbert-space-operator-has-a-nested-pair-of-nontrivial-try2.lean](051-every-hilbert-space-operator-has-a-nested-pair-of-nontrivial-try2.lean)

## Result
Let H be a separable, infinite-dimensional complex Hilbert space and let T be a bounded operator on H. Then T has two closed invariant subspaces V and W with

  {0} ⊊ V ⊊ W ⊊ H.

So T can be triangularized two steps deep, not just one. In particular, no operator on H has exactly one nontrivial closed invariant subspace. Without the hypothesis, that statement is not known. Suppose T had exactly one such subspace, a line spanned by an eigenvector. Then T compressed to the orthogonal complement of that line would have no nontrivial closed invariant subspace, and no known argument rules that out.

## How it follows from the hypothesis
1. **Separability passes to subspaces.** Every submodule of the separable metric space H is itself separable.
2. **Inner step (restriction).** Suppose V is closed, S-invariant and infinite-dimensional. Then V is a separable, infinite-dimensional, complete complex Hilbert space, and S restricted and co-restricted to V is a bounded operator R on V. The hypothesis applied to R gives a closed W' in V with W' ≠ 0 and W' ≠ V. Let W be its image in H.
   - W is closed, because the inclusion of a closed subspace is a closed map.
   - W is nonzero and W ≠ V, because taking images under the injective inclusion is injective.
   - W lies inside V.
   - W is S-invariant, because S applied to an element of W is the image of R applied to an element of W'.
3. **Outer step (adjoint and orthogonal complement).** Suppose V is closed and T-invariant, and V^⊥ is infinite-dimensional.
   - V^⊥ is invariant under T*, because ⟨u, T*x⟩ = ⟨Tu, x⟩ = 0.
   - Step 2 applied to T* on V^⊥ gives a closed W with 0 ≠ W ⊊ V^⊥ and W invariant under T*.
   - Set U = W^⊥. It is closed and T-invariant, because ⟨w, Tx⟩ = ⟨T*w, x⟩ = 0.
   - V ⊆ V^⊥⊥ ⊆ W^⊥ = U.
   - U ≠ V: if they were equal, then W = W^⊥⊥ = V^⊥, which is impossible.
   - U ≠ H: if W^⊥ = H, then W = W^⊥⊥ = 0.
4. **Main argument.** The hypothesis applied to T gives a closed invariant V with 0 ≠ V ≠ H.
   - If V is infinite-dimensional, step 2 gives W with 0 ⊊ W ⊊ V ⊊ H.
   - If V is finite-dimensional, then V^⊥ is infinite-dimensional, since otherwise H = V ⊔ V^⊥ would be finite-dimensional. Step 3 then gives U with 0 ⊊ V ⊊ U ⊊ H.

## Why the hypothesis is needed
The hypothesis is used twice, on two different operators and two different Hilbert spaces: once on T acting on H, and once on either T restricted to V or T* acting on V^⊥. Taking the smaller subspace alone gives back the open invariant subspace problem, so the Result is at least as strong as that problem and cannot be proved outright with current knowledge. Getting the second, nested subspace takes a real extra argument. That argument either restricts T to an infinite-dimensional invariant subspace, or passes to the adjoint on the orthogonal complement and takes complements again. It relies on Hilbert-space structure: orthogonal complements, the identity W^⊥⊥ = W for closed W, and H = V ⊔ V^⊥.

```lean
open scoped InnerProductSpace

/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
has two nested closed invariant subspaces `⊥ < V < W < ⊤`. -/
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
- **MATCH.** The English headline says that ⊥ < V < W < ⊤, with V and W both closed and T-invariant. That is exactly Result. The extra sentence "no operator on H has exactly one nontrivial closed invariant subspace" follows directly from Result. The surrounding commentary goes beyond Result and has a flaw: it says an operator with exactly one invariant subspace would have a line spanned by an eigenvector as that subspace. Nothing forces that subspace to be a line, so the illustration is misleading. Still, the formal claim itself matches Result. I'd call this a YES, though a weak one.
- **FROM_WILD.** Result is equivalent to the Hypothesis, so it is a restatement, not a consequence.
  - Result ⇒ Hypothesis: take V.
  - Hypothesis ⇒ Result: the argument restricts T to V, or applies the hypothesis to T* on V^⊥. Both are routine textbook moves.
  - The proof says itself that "the Result is at least as strong as that problem". Being as strong as the hypothesis is not the same as resting on its wild content. Here the wild part is just applied twice in a trivial way. "Every operator can be triangularized two steps deep" is the invariant subspace problem (ISP) in slightly different form.
  - This is a textbook case of "restatement / instantiated use", so the answer is NO.
- **NOVELTY.** A stronger version is already folklore. If the ISP has a positive answer, Zorn's lemma applied to a maximal chain of invariant subspaces gives every operator a maximal nest that triangularizes it. That implies infinitely many nested invariant subspaces, not just two. arXiv 1902.09989 states this explicitly. Radjavi–Rosenthal's *Invariant Subspaces* is the standard reference for this kind of triangularization argument. Enflo's 2023 claim is still not accepted, so the Hypothesis is still open.
- **Verdict:** not worth keeping. This is a cosmetic corollary that is equivalent to the hypothesis and weaker than the known maximal-nest consequence.

Sources:
- [Hereditarily antisymmetric operator algebras (arXiv 1902.09989)](https://arxiv.org/pdf/1902.09989)
- [Invariant subspace problem – Wikipedia](https://en.wikipedia.com/wiki/Invariant_subspace_problem)
- [Some recent results on invariant subspaces (Canad. Math. Bull.)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/08EB255458461300D57680DD3A29D5AF/S0008439500062743a.pdf/some-recent-results-on-invariant-subspaces.pdf)
- [The Invariant Subspace Problem (arXiv 2002.11533)](https://arxiv.org/pdf/2002.11533)
