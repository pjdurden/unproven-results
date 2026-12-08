# Every operator on separable infinite-dimensional Hilbert space has a two-step flag of closed invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [051-every-operator-on-separable-infinite-dimensional-hilbert-spa-try1.lean](051-every-operator-on-separable-infinite-dimensional-hilbert-spa-try1.lean)

## Result
Let T be a bounded linear operator on a separable, infinite-dimensional complex Hilbert space H. Then there are closed subspaces V₁ and V₂ with

  {0} ⊊ V₁ ⊊ V₂ ⊊ H

such that T maps V₁ into V₁ and V₂ into V₂. In other words, every such T can be block-triangularized at least twice, using three diagonal blocks, all of them nonzero.

## How it follows from the hypothesis
1. (`sub_step`) Suppose V is a closed, infinite-dimensional subspace that S maps into itself. Then V is itself a complete Hilbert space. It is separable because it sits inside a separable metric space, and it is infinite-dimensional. Restrict S to V using `codRestrict`. The hypothesis then gives a nontrivial closed invariant subspace W of V. Its image in H is closed, because V is closed and so the inclusion is a closed map. The image is nonzero. It is strictly contained in V, because a vector of V outside W stays outside the image. It is S-invariant. So we get a closed invariant W with 0 ≠ W ⊊ V.
2. (`main`) Apply the hypothesis to T to get a closed invariant V with V ≠ 0 and V ≠ H.
3. If V is infinite-dimensional, step 1 gives W ⊊ V, and the flag W ⊊ V ⊊ H works.
4. If V is finite-dimensional, then Vᗮ is infinite-dimensional, because V ⊔ Vᗮ = H and H is infinite-dimensional. Vᗮ is closed. It is invariant under the adjoint T*, since ⟪u, T*x⟫ = ⟪Tu, x⟫ = 0 for u ∈ V and x ∈ Vᗮ.
5. Apply step 1 to T* on Vᗮ to get a closed, T*-invariant W with 0 ≠ W ⊊ Vᗮ. Then Wᗮ is closed and T-invariant, since ⟪u, Tx⟫ = ⟪T*u, x⟫ = 0 for u ∈ W and x ∈ Wᗮ.
6. V ≤ Wᗮ because W ⊆ Vᗮ. The inclusion is strict: if V = Wᗮ, then Vᗮ = Wᗮᗮ = W because W is closed, which contradicts W ⊊ Vᗮ. Also Wᗮ ≠ H: otherwise W = Wᗮᗮ = Hᗮ = 0. So V ⊊ Wᗮ ⊊ H is the flag.

## Why the hypothesis is needed
The Result implies the Hypothesis right away: V₁ alone is a nontrivial closed invariant subspace. This is the `reverse` theorem below. So the Result is equivalent to the invariant subspace problem for these spaces, which is open, and it cannot be proved without the hypothesis. It is still a real strengthening of a single invariant subspace. To get the second step you have to apply the hypothesis a second time, either to a restricted operator or to the adjoint on an orthogonal complement. When V is finite-dimensional, you also need the duality between T-invariant and T*-invariant closed subspaces to build an invariant subspace strictly above V.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
admits a strict flag `0 < V₁ < V₂ < ⊤` of closed invariant subspaces. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V₁ V₂ : Submodule ℂ H,
        IsClosed (V₁ : Set H) ∧ IsClosed (V₂ : Set H) ∧
        ⊥ < V₁ ∧ V₁ < V₂ ∧ V₂ < ⊤ ∧
        (∀ x ∈ V₁, T x ∈ V₁) ∧ (∀ x ∈ V₂, T x ∈ V₂)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement is exactly the Lean `Result`: two closed invariant subspaces with {0} ⊊ V₁ ⊊ V₂ ⊊ H. The phrase "three nonzero diagonal blocks" is a correct reading of the strict inequalities. It adds nothing beyond `Result`.
- **From wild: NO, because it is a restatement.** The writeup itself shows `Result → Hypothesis` right away (take V₁). So `Result` is logically equivalent to the invariant subspace problem for separable Hilbert spaces. Its truth does rest on the open problem, but only because it is the open problem in slightly stronger-looking form. The hypothesis is not decorative: it is used twice, once on a restriction and once on the adjoint acting on Vᗮ. Still, the proof is the standard "apply the invariant subspace property again to a restriction or compression" argument. That argument is the one-step case of the Radjavi–Rosenthal Triangularization Lemma: if every operator in a class that is closed under restrictions and quotients has a nontrivial invariant subspace, then every operator in the class is triangularizable, meaning it has a maximal chain of invariant subspaces. A two-step flag is a tiny piece of that, and what it would say about ISP is long known. It is not a new consequence of the wild claim. The duality step (T-invariant M ↔ T*-invariant Mᗮ) is textbook. Since the result is equivalent to the hypothesis and follows from it by folklore, I answer NO.
- **Novelty: KNOWN.** The Triangularization Lemma in Radjavi–Rosenthal (*Invariant Subspaces*; *Simultaneous Triangularization*, Springer 2000) gives far more than this: a full maximal nest, not just a length-2 flag. My search did not turn up an explicit sentence saying "ISP ⇔ every operator is triangularizable". The direction that matters here (ISP for the class ⇒ maximal chains) is standard. Searched: "invariant subspace problem equivalent every operator triangularizable maximal nest Radjavi Rosenthal".
- **Verdict:** Not worth keeping. The Lean proof is correct, but the result is an equivalent reformulation of the hypothesis, obtained by a routine and already known iteration argument.

Sources:
- [Radjavi–Rosenthal, Simultaneous Triangularization (Springer)](https://link.springer.com/978-0-387-98466-7)
- [Infinite-Dimensional Triangularizable Algebras (arXiv 1803.07214)](https://arxiv.org/pdf/1803.07214)
- [From Local to Global Triangularization](https://www.academia.edu/80689369/From_Local_to_Global_Triangularization)
- [Rosenthal, Some recent results on invariant subspaces](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/08EB255458461300D57680DD3A29D5AF/S0008439500062743a.pdf/some-recent-results-on-invariant-subspaces.pdf)
- [Wikipedia: Invariant subspace](https://Www.wikipedia.org/wiki/Invariant_subspace)
