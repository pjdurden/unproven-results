# A nonzero vector and a nonzero orthogonal vector that every power of the operator keeps apart

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [051-a-nonzero-vector-and-a-nonzero-orthogonal-vector-that-every-try1.lean](051-a-nonzero-vector-and-a-nonzero-orthogonal-vector-that-every-try1.lean)

## Result
Let T be any bounded operator on a separable, infinite-dimensional complex Hilbert space H. Then there are nonzero vectors x and y in H with

  ⟨y, Tⁿ x⟩ = 0 for every n ≥ 0.

Equivalently, y is orthogonal to the whole orbit x, Tx, T²x, ... of x. So x is not a cyclic vector for T, and this can be witnessed by a single nonzero vector y. By linearity, ⟨y, p(T) x⟩ = 0 also holds for every polynomial p.

## How it follows from the hypothesis
1. Apply the hypothesis to T. This gives a closed subspace V with V ≠ {0}, V ≠ H and T(V) ⊆ V.
2. By induction on n, Tⁿ x ∈ V for every x ∈ V and every n (lemma `orbit_mem`).
3. Because V is closed and H is complete, V^⊥⊥ is the closure of V, which is V itself. If V^⊥ were {0}, then V = {0}^⊥ = H, which contradicts V ≠ H. So V^⊥ ≠ {0} (lemma `orth_ne_bot`).
4. Pick a nonzero x in V (possible since V ≠ {0}) and a nonzero y in V^⊥ (from step 3).
5. Each Tⁿ x lies in V by step 2, and y lies in V^⊥, so ⟨y, Tⁿ x⟩ = 0.

The converse also holds and is proved below as `reverse`:
6. Let W be the closure of the span of the orbit {Tⁿ x}. W is T-invariant: T maps the span into itself, and since T is continuous the preimage of the closed set W under T is closed, so it contains W.
7. W ≠ {0} because x ∈ W and x ≠ 0.
8. W lies inside the closed subspace (span{y})^⊥, since every orbit vector is orthogonal to y. If W were all of H, then y would be orthogonal to itself, so y = 0, which is a contradiction. So W ≠ H.

## Why the hypothesis is needed
Steps 6 to 8 show that the Result implies the Hypothesis. The two statements are therefore equivalent: a proof of the Result without the hypothesis would settle the invariant subspace problem for Hilbert space, which is still open. The Hilbert structure enters through orthogonal complements: a nonzero orthogonal witness y exists because V^⊥⊥ equals the closure of V. That fact has no analogue in general Banach spaces, where there are operators for which every nonzero vector is cyclic.

```lean
open scoped InnerProductSpace

/-- Every bounded operator on a separable infinite-dimensional complex Hilbert space
admits nonzero vectors `x`, `y` with `y` orthogonal to every iterate `T^n x`. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, ⟪y, (⇑T)^[n] x⟫_ℂ = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is not worth keeping. The Result is just the invariant subspace problem written another way.

- **Match.** The English says what the Lean says: there are nonzero x and y with ⟨y, Tⁿx⟩ = 0 for every n in ℕ, which covers n ≥ 0. The extra remarks are harmless. "x is not cyclic" follows directly. The polynomial version follows by linearity, since the inner product is linear in its second argument. The English does not claim more than the Lean statement.
- **From the wild part.** The submission proves the converse itself (the `reverse` direction, steps 6–8), so Hypothesis and Result are equivalent. That makes the Result a restatement, not a consequence that needs the wild part. The translation also uses only textbook facts. In a Hilbert space, a closed subspace W is proper exactly when its orthogonal complement W^⊥ is nonzero. And T has a nontrivial closed invariant subspace exactly when some nonzero vector is not cyclic for T. The "orthogonal witness y" is just the Hilbert-space way of saying "x is not cyclic". The note that this fails in Banach spaces is a framing point, not new content.
- **Novelty.** The fact that "no nontrivial closed invariant subspace" is the same as "every nonzero vector is cyclic" is a standard reformulation, stated in survey material (e.g. the arXiv preprint 2007.12647 and the Wikipedia article). It notes Read's operator on ℓ¹, where every nonzero vector is cyclic. My search found no source that states the problem in terms of a vector orthogonal to the orbit. That version is the routine Hilbert-space dual of the cyclic-vector form. The problem itself is still open, and Enflo's 2023 preprint has not been accepted.
- **Search:** "invariant subspace problem equivalent every nonzero vector cyclic orthogonal to orbit".

Sources:
- [Invariant subspace problem (Wikipedia)](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
- [Linear Dynamical Systems (arXiv 2007.12647)](https://arxiv.org/pdf/2007.12647)
- [On Read's type operators on Hilbert spaces (arXiv 1301.6226)](https://arxiv.org/pdf/1301.6226)
- [Orbital and strongly orbital spaces (arXiv 1209.0973)](https://arxiv.org/pdf/1209.0973)
