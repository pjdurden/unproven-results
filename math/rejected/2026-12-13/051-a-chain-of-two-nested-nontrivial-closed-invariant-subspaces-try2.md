# A chain of two nested nontrivial closed invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [051-a-chain-of-two-nested-nontrivial-closed-invariant-subspaces-try2.lean](051-a-chain-of-two-nested-nontrivial-closed-invariant-subspaces-try2.lean)

## Result
Take any bounded operator T on a separable, infinite-dimensional complex Hilbert space H. Then T has two closed invariant subspaces V and W with

  0 ⊊ V ⊊ W ⊊ H.

So T can be triangularized two steps deep, not just one. It has a strictly nested pair of nontrivial closed invariant subspaces.

## How it follows from the hypothesis
1. **Shrinking lemma (`shrink`).** Let V be a closed T-invariant subspace of H that is infinite-dimensional. As a Hilbert space in its own right, V is complete (because it is closed) and separable (because it sits inside a separable metric space). Restrict T to V by co-restricting T ∘ ι to V, which gives an operator S on V. Apply the hypothesis to S on V. This gives a nontrivial proper closed S-invariant subspace U of V. Push U into H through the inclusion and call the image W. Then:
   - W is closed, because the inclusion of a closed set is a closed embedding.
   - W ≠ 0, because the inclusion is injective.
   - W ⊊ V, because U ≠ V.
   - W is T-invariant.
2. Apply the hypothesis to T itself. This gives a nontrivial proper closed invariant subspace V.
3. **Case: V is infinite-dimensional.** Step 1 gives W with 0 ⊊ W ⊊ V ⊊ H.
4. **Case: V is finite-dimensional.** Then V^⊥ is infinite-dimensional. Otherwise H = V ⊔ V^⊥ would be finite-dimensional, since V is complete and so has an orthogonal projection. V^⊥ is closed. It is also invariant under the adjoint T†, because ⟨u, T†x⟩ = ⟨Tu, x⟩ = 0.
5. Apply step 1 to T† and V^⊥. This gives a closed T†-invariant subspace U with 0 ⊊ U ⊊ V^⊥.
6. U^⊥ is closed and T-invariant, because ⟨u, Tx⟩ = ⟨T†u, x⟩ = 0. The chain is strict at every step:
   - V ⊆ V^⊥⊥ ⊆ U^⊥.
   - U^⊥ ≠ V: otherwise U = U^⊥⊥ = V^⊥, using that U is complete.
   - U^⊥ ≠ H: otherwise U ⊆ U^⊥⊥ = H^⊥ = 0.
   
   So 0 ⊊ V ⊊ U^⊥ ⊊ H.

## Why the hypothesis is needed
The hypothesis is used twice: once on T (step 2) and once on an operator on a subspace (step 1, applied to T or to T†). Both steps live entirely inside the separable, infinite-dimensional case, which is the case that is still open.

Result also implies the hypothesis directly, since the larger subspace W is already a nontrivial closed invariant subspace (`reverse` below). That means proving Result on its own would solve the invariant subspace problem for Hilbert space.

The extra content of Result is the second, strictly nested invariant subspace. Getting it needs two things beyond the hypothesis: restricting the operator to an invariant subspace, and the duality between T and its adjoint, which handles the finite-dimensional case.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
admits a strictly nested pair of nontrivial closed invariant subspaces
`0 < V < W < H`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V W : Submodule ℂ H,
        IsClosed (V : Set H) ∧ IsClosed (W : Set H) ∧ ⊥ < V ∧ V < W ∧ W < ⊤ ∧
        (∀ x ∈ V, T x ∈ V) ∧ (∀ x ∈ W, T x ∈ W)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result: two closed T-invariant subspaces with 0 ⊊ V ⊊ W ⊊ H, for every bounded T on a separable, infinite-dimensional complex Hilbert space. The phrase "triangularized two steps deep" is informal but adds no claim beyond the Lean statement.
- **From wild: no, because Result is a restatement.** The proof's own `reverse` direction shows Result ⇔ Hypothesis, so Result is just an equivalent form of the open invariant subspace problem. Getting the second subspace only takes routine steps: apply the hypothesis again to the restriction of T, or to the adjoint T* on V^⊥, then take orthogonal complements. These are standard textbook reductions. The finite-dimensional case doesn't even need the hypothesis there: a nonzero finite-dimensional invariant V contains an eigenvector, which gives a 1-dimensional invariant subspace. The hypothesis is applied twice, but each application is a plain instance and adds nothing new. Result is far weaker than the standard consequence below.
- **Novelty: known (folklore).** It is standard that if the invariant subspace problem has a positive answer for all operators on separable Hilbert space, then every operator is triangularizable. The argument is Zorn's lemma to get a maximal nest, then applying the hypothesis to compressions to the gaps of that nest, which forces each gap to have dimension at most 1 (Radjavi–Rosenthal, *Invariant Subspaces*; Ringrose). That gives infinitely long chains, not just two steps. My web search turned up equivalent formulations of the problem (Dyer–Pedersen–Porcelli on reductive operators, Nordgren–Radjavi–Rosenthal on idempotent pairs, a Hankel-operator version) but no source stating Result as anything new. I'm citing the triangularization fact from memory of those books; the search didn't confirm it directly. The problem is still open (Enflo's 2023 preprint is unconfirmed), so Result has exactly the same status as the hypothesis.
- **Verdict:** not worth keeping. It is a trivial equivalent restatement and much weaker than the known "ISP ⇒ triangularizable" consequence.

Sources:
- [An equivalent formulation of the invariant subspace conjecture (Bull. AMS 1972)](https://www.ams.org/journals/bull/1972-78-06/S0002-9904-1972-13090-8)
- [Invariant subspace problem – Wikipedia](https://en.wikipedia.com/wiki/Invariant_subspace_problem)
- [MathWorld: Invariant Subspace Problem](https://mathworld.wolfram.com/InvariantSubspaceProblem.html)
- [Some recent results on invariant subspaces (Canad. Math. Bull.)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/08EB255458461300D57680DD3A29D5AF/S0008439500062743a.pdf/some-recent-results-on-invariant-subspaces.pdf)
- [A geometric equivalent of the invariant subspace problem (Proc. AMS 1976)](https://www.ams.org/proc/1976-061-01/S0002-9939-1976-0430822-9/)
- [The invariant subspace problem and Rosenblum operators I (arXiv)](https://arxiv.org/pdf/2506.15270)
