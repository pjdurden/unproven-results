# Every operator on a separable infinite-dimensional Hilbert space has two strictly nested nontrivial closed invariant subspaces

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [051-every-operator-on-a-separable-infinite-dimensional-hilbert-s-try2.lean](051-every-operator-on-a-separable-infinite-dimensional-hilbert-s-try2.lean)

## Result
Assume the hypothesis. Let H be a separable, infinite-dimensional complex Hilbert space and T a bounded operator on H. Then there are closed T-invariant subspaces V₁ and V₂ with 0 ≠ V₁ ⊊ V₂ ≠ H. So the chain 0 < V₁ < V₂ < H has length 3. This gives two steps of a block upper-triangular form for T, where the hypothesis alone gives one step.

## How it follows from the hypothesis
1. **Descent lemma (`sub_step`).** Let K be a closed, infinite-dimensional subspace of H and S an operator that leaves K invariant.
   - K is complete because it is closed in a complete space. It is separable because it is a subset of a separable metric space.
   - So K is a separable, infinite-dimensional Hilbert space, and S restricts to an operator R : K → K.
   - The hypothesis gives a closed R-invariant subspace W of K with W ≠ 0 and W ≠ K.
   - Its image U in H has these properties:
     - U is closed, because the inclusion of a closed subset is a closed map.
     - U is nonzero and U ⊊ K, because pushing a subspace forward along the inclusion is injective on subspaces.
     - U is S-invariant.
2. Apply the hypothesis to T. This gives a closed T-invariant subspace V with 0 ≠ V ≠ H.
3. **Case: V is infinite-dimensional.** Step 1 with K = V and S = T gives U with 0 ≠ U ⊊ V. Take V₁ = U and V₂ = V.
4. **Case: V is finite-dimensional.**
   - Every x splits as Px + (x − Px), where P is the orthogonal projection onto V. So V + V⊥ = H.
   - If V⊥ were finite-dimensional, H would be finitely generated, which is false. So V⊥ is infinite-dimensional.
5. V⊥ is closed. It is invariant under the adjoint T*, because ⟨u, T*x⟩ = ⟨Tu, x⟩ = 0 for every u in V and x in V⊥.
6. Step 1 with K = V⊥ and S = T* gives a closed T*-invariant subspace W with 0 ≠ W ⊊ V⊥.
7. Set V₂ = W⊥. Then:
   - V₂ is closed.
   - V₂ is T-invariant, because ⟨w, Tx⟩ = ⟨T*w, x⟩ = 0 for every w in W and x in W⊥.
   - V ⊆ V⊥⊥ ⊆ W⊥.
   - V ≠ W⊥. Otherwise V⊥ = W⊥⊥ = W, which contradicts W ⊊ V⊥.
   - W⊥ ≠ H. Otherwise W = W⊥⊥ = H⊥ = 0.
   - Take V₁ = V.

## Why the hypothesis is needed
The Result gives every such operator a nontrivial closed invariant subspace, namely V₁. Without the hypothesis, that existence statement is the open invariant subspace problem itself. For general operators, no unconditional method is known that produces even one such subspace, let alone a nested pair.

The hypothesis is also used twice in the proof, not once:
- once for T on H;
- once more for a restriction of either T or T* to a proper infinite-dimensional subspace.

The second use relies on the adjoint and orthogonal-complement duality. That duality is special to Hilbert space, so the argument does not carry over to Banach spaces.

```lean
/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
admits a chain `0 < V₁ < V₂ < H` of closed invariant subspaces. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V₁ V₂ : Submodule ℂ H,
        IsClosed (V₁ : Set H) ∧ IsClosed (V₂ : Set H) ∧
        V₁ ≠ ⊥ ∧ V₁ < V₂ ∧ V₂ ≠ ⊤ ∧
        (∀ x ∈ V₁, T x ∈ V₁) ∧ (∀ x ∈ V₂, T x ∈ V₂)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim says what Result says: V₁ ≠ 0, V₁ ⊊ V₂, V₂ ≠ H, and both are closed and T-invariant. The one-line summary leaves out "complex," but the Result section states it, so the claim is not stronger than the Lean.
- **FROM_WILD:** I say NO because Result is just the Hypothesis restated in a slightly stronger form.
  - Result directly implies the Hypothesis: V₁ is itself a nontrivial closed invariant subspace.
  - The Hypothesis gives Result by a routine argument. You apply it a second time to T restricted to a subspace, or to T* on an orthogonal complement. Anyone working in operator theory would see this as standard.
  - So Result is logically equivalent to the open problem. All of its difficulty is the Hypothesis itself, and the extra step is a textbook manoeuvre.
  - The "If true" line of the hypothesis already says the problem implies triangularization steps. A chain of length 3 is a weak special case of that.
- **NOVELTY:** This is already known, in a stronger form, as the Radjavi–Rosenthal Triangularization Lemma. It says: if every collection of operators with some property P, on a space of dimension greater than 1, has a nontrivial invariant subspace, then every collection with P is triangularizable. That means a maximal chain of invariant subspaces, which is far more than a chain of length 3. Taking P to be "a single operator on a separable infinite-dimensional Hilbert space, and its restrictions or quotients" gives full triangularization from the Hypothesis.
  - I'm inferring that the lemma applies to single operators on Hilbert space. The search results don't name that case explicitly.
  - Search used: "invariant subspace problem positive answer implies every operator Hilbert space triangularizable Radjavi Rosenthal".
  - Sources: [From Local to Global Triangularization](https://www.academia.edu/80689369/From_Local_to_Global_Triangularization), [Infinite-Dimensional Triangularizable Algebras (arXiv 1803.07214)](https://arxiv.org/pdf/1803.07214), [Invariant subspaces for operator semigroups (arXiv 0903.5412)](https://arxiv.org/pdf/0903.5412), [Near triangularizability implies triangularizability (Canad. Math. Bull.)](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/near-triangularizability-implies-triangularizability/F502B38EF7AB609E2DFA6E09D95DD59F), [Invariant subspace problem – Wikipedia](https://en.wikipedia.com/wiki/Invariant_subspace_problem).
- **Verdict:** Not worth keeping. It is a near-restatement of the Hypothesis and a weak special case of a known conditional result.
