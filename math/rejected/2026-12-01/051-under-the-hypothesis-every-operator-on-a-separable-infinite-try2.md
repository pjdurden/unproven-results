# Under the hypothesis, every operator on a separable infinite-dimensional complex Hilbert space has infinitely many closed invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [051-under-the-hypothesis-every-operator-on-a-separable-infinite-try2.lean](051-under-the-hypothesis-every-operator-on-a-separable-infinite-try2.lean)

## Result
Let H be a separable, infinite-dimensional complex Hilbert space and let T be a bounded operator on H. Then T has infinitely many closed invariant subspaces. So the lattice Lat(T) is never just {0, H}, and it is never any other finite lattice either. In particular, for every n, T has at least n different nontrivial closed invariant subspaces.

## How it follows from the hypothesis
For each n we prove the following by induction on n, for all such H and T at once: there are n different closed T-invariant subspaces, none of them {0} or H.

1. Base case (n = 0): there is nothing to prove.
2. Step: the hypothesis gives a closed T-invariant subspace V with {0} ≠ V ≠ H. We split into two cases.
3. Case 1, V is infinite-dimensional. V is a closed subspace of H, so it is complete and separable. The restriction T|V is a bounded operator on V. The induction hypothesis gives n different nontrivial closed T|V-invariant subspaces of V. Their images in H are closed (V is closed), T-invariant, nonzero, and different from V. They are also pairwise different, because taking the image is injective. Adding V itself gives n+1 subspaces.
4. Case 2, V is finite-dimensional. Then V⊥ is infinite-dimensional. Otherwise H = V ⊕ V⊥ would be finite-dimensional. V⊥ is closed and invariant under the adjoint T*, because ⟨v, T*x⟩ = ⟨Tv, x⟩. Apply the induction hypothesis to T* restricted to V⊥. This gives n different subspaces W_i ⊆ V⊥, each nonzero, different from V⊥, closed and T*-invariant.
5. Take orthogonal complements: U_i = W_i⊥. Each U_i is closed and T-invariant, because ⟨w, Tx⟩ = ⟨T*w, x⟩. Each U_i contains V⊥⊥ ⊇ V, so it is not {0}. It is not H, because W_i ≠ {0}. It is not V, because W_i = W_i⊥⊥ ≠ V⊥. The U_i are pairwise different, because taking the complement is injective on closed subspaces. Adding V gives n+1 subspaces.
6. To finish: if the set of closed invariant subspaces were finite with m elements, apply step 2 with n = m+1. The m+1 different members would inject into a set of size m, which is impossible.

## Why the hypothesis is needed
The result implies the hypothesis back (the `reverse` theorem below). An infinite set of closed invariant subspaces must contain one that is neither {0} nor H. So the result is exactly as hard as the invariant subspace problem on separable Hilbert space, which is open. The proof uses the hypothesis repeatedly: once at each level of the induction, each time on a different Hilbert space (an invariant subspace, or the orthogonal complement of a finite-dimensional one) and on a different operator (a restriction of T, or of T*). A single use would only give one nontrivial invariant subspace.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
has infinitely many closed invariant subspaces. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      Set.Infinite {V : Submodule ℂ H | IsClosed (V : Set H) ∧ ∀ x ∈ V, T x ∈ V}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` says the set of all closed T-invariant submodules is infinite, and the trivial ones {0} and H are included in that set. The English says T has infinitely many closed invariant subspaces. Saying there are at least n nontrivial ones for every n means the same thing, because adding or removing two members does not change whether a set is infinite. The English claims nothing beyond `Result`.
- **FROM_WILD.** `Result` implies `Hypothesis`, since an infinite set must contain a member other than {0} and H. So `Result` is equivalent to the open invariant subspace problem (ISP) on separable Hilbert space, and known mathematics cannot prove it. The hypothesis does real work. It is applied again on different Hilbert spaces and different operators: restrictions of T, and T* on orthogonal complements. So the hypothesis is not just instantiated once or decorative. Strictly, the result is a strengthening that is equivalent to the hypothesis, not a special case of it. The downside is that it adds no content beyond ISP: it holds exactly when ISP holds.
- **NOVELTY.** This is standard folklore. If every operator on every separable Hilbert space has a nontrivial invariant subspace, Zorn's lemma plus the same restriction/compression step makes every operator triangularizable. That means T has a maximal nest of invariant subspaces, and in infinite dimensions such a nest is infinite, in fact uncountable. That is a stronger statement than `Result`. The hypothesis text itself already points at this ("every operator would admit at least one step of triangularization"). This kind of reduction is the starting point of the triangularization and nest-algebra theory in Radjavi–Rosenthal, *Invariant Subspaces* (1973), and in *Simultaneous Triangularization*. Caveat: my two web searches did not turn up a page stating "ISP ⇒ infinitely many invariant subspaces" word for word, so "KNOWN" is my own judgement that this is folklore, not a cited source. The searches did confirm that ISP is still open for separable Hilbert space and that Enflo's 2023 preprint is unverified.
- **Verdict.** The formalization is correct and honest, but the result is not worth keeping. It is a routine strengthening of ISP that is equivalent to it, and the folklore triangularization consequence already contains it. It does not open a new route to anything.
- **Searches.** (1) "invariant subspace problem positive answer implies every operator has maximal nest uncountably many invariant subspaces Radjavi Rosenthal"; (2) "\"invariant subspace\" problem affirmative every operator triangularizable maximal nest Zorn Hilbert space folklore".

Sources:
- [Wikipedia: Invariant subspace problem](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
- [Enflo, On the invariant subspace problem in Hilbert spaces (arXiv 2305.15442)](https://arxiv.org/pdf/2305.15442)
- [Chalendar–Partington, Recent perspectives on the Invariant Subspace Problem (arXiv 2507.21834)](https://arxiv.org/html/2507.21834v1)
- [Rosenthal, Some recent results on invariant subspaces (Canad. Math. Bull.)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/08EB255458461300D57680DD3A29D5AF/S0008439500062743a.pdf/some-recent-results-on-invariant-subspaces.pdf)
- [The invariant subspace problem for rank one perturbations (arXiv 1707.07836)](https://arxiv.org/pdf/1707.07836)
- [Unicellular operators (Trans. AMS 1984)](https://www.ams.org/tran/1984-284-01/S0002-9947-1984-0742423-2/)
