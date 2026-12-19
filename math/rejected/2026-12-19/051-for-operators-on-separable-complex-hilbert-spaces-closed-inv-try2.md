# For operators on separable complex Hilbert spaces, closed invariant subspaces leave no gap of dimension two or more

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [051-for-operators-on-separable-complex-hilbert-spaces-closed-inv-try2.lean](051-for-operators-on-separable-complex-hilbert-spaces-closed-inv-try2.lean)

## Result
Let H be a separable complex Hilbert space of any dimension, finite or infinite, and let T be a bounded operator on H. Suppose M ⊆ N are closed T-invariant subspaces and the relative complement N ⊖ M = N ∩ M^⊥ has dimension at least 2 (it is not contained in any line). Then some closed T-invariant subspace L satisfies M ⊊ L ⊊ N.

So between any two nested closed invariant subspaces, the gap can always be refined unless it is at most one-dimensional. In particular, in any maximal chain of closed T-invariant subspaces, each jump has dimension at most 1. The listed consequence only gives a first step. This result says every step of a maximal chain is one-dimensional, i.e. complete triangularization.

## How it follows from the hypothesis
1. Set K = N ∩ M^⊥. It is closed, so it is a complete Hilbert space. It is separable because it is a subspace of a separable metric space.
2. Compress T to K: S = J* T J, where J : K → H is the inclusion and J* is its adjoint. Then ⟨u, T x⟩ = ⟨u, S x⟩ for all u, x in K.
3. Find a closed subspace V of K with V ≠ 0, V ≠ K and S(V) ⊆ V:
   - If K is infinite-dimensional, this is the Hypothesis applied to S on K.
   - If K is finite-dimensional, S has an eigenvector u, because ℂ is algebraically closed and K ≠ 0. Take V = ℂu. It is a proper subspace because dim K ≥ 2.
4. For x in V and u in V^⊥ (taken inside K), step 2 gives ⟨u, T x⟩ = ⟨u, S x⟩ = 0.
5. Let W be the image of V^⊥ in H, and set L = N ∩ W^⊥. L is closed because it is an intersection of closed sets.
6. M ⊆ L, since K ⊆ M^⊥. M ≠ L: a nonzero v in V lies in L and in M^⊥, so it cannot lie in M.
7. L ≠ N: V ≠ K, so V^⊥ ≠ 0 (V is closed in K, so orthogonal projection onto it exists). A nonzero u in V^⊥ lies in N but not in L.
8. L is T-invariant. Take x in L and write x = m + k with m in M and k in M^⊥.
   - k = x − m lies in N, so k lies in K.
   - k is orthogonal to V^⊥, because x and m both are. Since V^⊥⊥ = V, this puts k in V.
   - For u in V^⊥: ⟨u, T x⟩ = ⟨u, T m⟩ + ⟨u, T k⟩. The first term is 0 because T m lies in M and u lies in M^⊥. The second is 0 by step 4.
   - T x also lies in N, since N is invariant. So T x lies in L.

## Why the hypothesis is needed
Take M = 0 and N = H with H separable and infinite-dimensional. Then the conclusion is exactly a nontrivial closed invariant subspace for an arbitrary T, which is the open problem itself, so Result cannot be proved without the Hypothesis. The argument also applies the Hypothesis to a different operator: the compression S of T, acting on a different space, the gap K. The step that transfers S-invariance in K back to T-invariance in H is the orthogonal decomposition in step 8.

```lean
/-- `V` is a closed subspace invariant under `T`. -/
def IsClosedInvariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (V : Submodule ℂ H) : Prop :=
  IsClosed (V : Set H) ∧ ∀ x ∈ V, T x ∈ V

/-- In a separable complex Hilbert space, if `M ⊆ N` are closed `T`-invariant subspaces
whose relative complement `N ∩ Mᗮ` is not contained in a line, then some closed
`T`-invariant subspace lies strictly between them. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] H) (M N : Submodule ℂ H),
    IsClosedInvariant T M → IsClosedInvariant T N → M ≤ N →
    (∀ v : H, ¬ (N ⊓ Mᗮ ≤ Submodule.span ℂ {v})) →
    ∃ L : Submodule ℂ H, IsClosedInvariant T L ∧ M < L ∧ L < N
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`. H can be any separable complex Hilbert space, finite or infinite-dimensional, with no finite-dimensionality assumption, just as in the Lean. M ⊆ N are closed T-invariant subspaces. "N ∩ M^⊥ is not contained in any line" is the Lean condition `∀ v, ¬ (N ⊓ Mᗮ ≤ span{v})`. The conclusion is that some closed invariant L sits strictly between M and N. The extra remark about maximal chains follows immediately from this, so it doesn't overclaim.
- **From the wild part.** The result really does depend on the hypothesis. Setting M = 0 and N = H gives the Hypothesis back exactly, so the two statements are equivalent. The proof also uses the Hypothesis in a real way: it applies it to a different operator (the compression of T to the gap K), not just to a special case of itself. Known mathematics alone cannot prove the result, because it contains the open problem. Under a strict reading, though, it is an equivalent reformulation of the Hypothesis. It is not a new consequence.
- **Novelty.** This is a standard textbook fact. If the invariant subspace problem has a positive answer, then every operator has a maximal nest of invariant subspaces whose gaps are at most one-dimensional, so every operator is upper triangular with respect to that nest. The usual proof is the same: Zorn's lemma, compress T to the gap, apply the Hypothesis there. This appears in Radjavi–Rosenthal, *Invariant Subspaces*, and in the literature on triangular forms (Ringrose). It is stated explicitly in [Hereditarily antisymmetric operator algebras (arXiv 1902.09989)](https://arxiv.org/pdf/1902.09989). The hypothesis entry itself tags its consequence "[theorem: conditional result known]". The proof's "one step versus every step" claim is just the routine Zorn's lemma and compression argument.
- **Verdict.** It is correct and genuinely conditional on the Hypothesis, but it is a known equivalent form of the invariant subspace problem. Not worth keeping as a new result.
- **Searches.** One web search: "invariant subspace problem equivalent every operator triangularizable maximal nest one-dimensional gaps compression Radjavi Rosenthal". Related results it turned up: [Nordgren–Radjavi–Rosenthal, A geometric equivalent of the ISP (Proc. AMS 1976)](https://www.ams.org/proc/1976-061-01/S0002-9939-1976-0430822-9/), [An equivalent formulation of the invariant subspace conjecture (Bull. AMS 1972)](https://www.ams.org/journals/bull/1972-78-06/S0002-9904-1972-13090-8), [Rosenthal's survey on recent invariant subspace results](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/08EB255458461300D57680DD3A29D5AF/S0008439500062743a.pdf/some-recent-results-on-invariant-subspaces.pdf), and [Wikipedia: Invariant subspace problem](https://en.wikipedia.com/wiki/Invariant_subspace_problem).
