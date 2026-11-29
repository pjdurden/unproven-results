# Closed invariant subspaces on every infinite-dimensional complex Hilbert space, separable or not

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [051-closed-invariant-subspaces-on-every-infinite-dimensional-com-try1.lean](051-closed-invariant-subspaces-on-every-infinite-dimensional-com-try1.lean)

## Result
Every bounded linear operator T on any infinite-dimensional complex Hilbert space H has a closed invariant subspace other than {0} and H. H may have any Hilbert dimension and does not need to be separable.

## How it follows from the hypothesis
1. Either H is separable or it is not. If H is separable, the hypothesis applies directly to T.
2. Suppose H is not separable. Then H is not the zero space, because a one-point space is separable (it is covered by the countable set {0}). So there is some x ≠ 0.
3. Let S be the linear span of the orbit {Tⁿx : n ∈ ℕ}. S is T-invariant, because T maps each generator Tⁿx to Tⁿ⁺¹x (lemma `orbit_span_invariant`, proved with `Submodule.span_le`).
4. Let V be the closure of S. V is closed by construction. V is still T-invariant, because T is continuous and maps S into S (lemma `closure_invariant`, using `map_mem_closure`).
5. V ≠ {0}, because x = T⁰x lies in S, which is contained in V.
6. V ≠ H. S is the span of a countable set over the separable field ℂ, so S is separable. Its closure V is therefore separable too. If V were all of H, then H would be separable, which contradicts step 2.

## Why the hypothesis is needed
The Result covers every separable infinite-dimensional complex Hilbert space as a special case, so it implies the Hypothesis directly. The `reverse` theorem below proves this. The Result is therefore exactly as hard as the invariant subspace problem, which is still open, so it cannot be proved without the hypothesis. Steps 2 to 6 show that the separable case is the only real difficulty: in a nonseparable space, the closed span of any single nonzero orbit already gives a nontrivial invariant subspace.

```lean
/-- Every bounded operator on any infinite-dimensional complex Hilbert space
(no separability assumed) has a nontrivial closed invariant subspace. -/
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim and the Lean `Result` say the same thing. Both cover every bounded operator on any infinite-dimensional complex Hilbert space, with no separability assumption, and both ask for a closed invariant subspace other than {0} and H. In Lean, `H : Type` only ranges over types in universe 0. That is a standard limit of the encoding and doesn't change the meaning. The English adds nothing beyond what `Result` says.
- **FROM_WILD:** NO. The write-up itself admits that `Result` and `Hypothesis` are equivalent, so this is the invariant subspace problem stated slightly more generally, not a new consequence. For separable H, the hypothesis is used as is: it is applied once to that H and that T, with no further argument. For nonseparable H, the hypothesis isn't used at all. That case is classical: take any nonzero x; the closed span of its orbit {Tⁿx} is invariant and separable, so it can't be all of H. This is the standard reason the problem is only ever stated for separable spaces. So the extra generality comes from a textbook fact, and the hard part is just the hypothesis restated. This is the "restatement or special case" situation, which means NO. Not worth keeping.
- **NOVELTY:** KNOWN. The standard statement of the problem limits it to separable spaces because the nonseparable case is easy, by the cyclic-subspace argument in step 6. The Wikipedia article and the related literature state the problem in this form and give the equivalent condition that every nonzero vector is cyclic. The one search I ran confirmed that equivalence but didn't return a source spelling out the nonseparable argument; I'm relying on standard knowledge for that part. Enflo's claimed proof (arXiv 2305.15442) is still not accepted, so the hypothesis remains open. That doesn't affect this verdict.
- Search run: "invariant subspace problem nonseparable Hilbert space trivial cyclic subspace closed span orbit".

Sources:
- [Invariant subspace problem (Wikipedia)](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
- [Enflo, On the invariant subspace problem in Hilbert spaces (arXiv 2305.15442)](https://arxiv.org/pdf/2305.15442)
- [A general approach to Read's type constructions (arXiv 1301.6143)](https://arxiv.org/pdf/1301.6143)
- [The invariant subspace problem and Rosenblum operators I (arXiv 2506.15270)](https://arxiv.org/pdf/2506.15270)
