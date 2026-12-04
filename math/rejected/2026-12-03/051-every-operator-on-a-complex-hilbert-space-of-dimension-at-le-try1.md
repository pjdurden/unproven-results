# Every operator on a complex Hilbert space of dimension at least 2 has a nontrivial closed invariant subspace

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [051-every-operator-on-a-complex-hilbert-space-of-dimension-at-le-try1.lean](051-every-operator-on-a-complex-hilbert-space-of-dimension-at-le-try1.lean)

## Result
Let H be any complex Hilbert space of dimension greater than 1. H may be finite-dimensional, separable, or non-separable. Then every bounded linear operator T on H has a closed subspace V with V ≠ {0}, V ≠ H and T(V) ⊆ V.

## How it follows from the hypothesis
The proof splits into three cases. Only the separable infinite-dimensional case uses the hypothesis.

1. **H is finite-dimensional.** Since dim H > 1, H is nontrivial. Over ℂ, T has an eigenvalue μ, so it has an eigenvector v ≠ 0 with Tv = μv. Take V = span{v}.
   - V is finite-dimensional, so it is closed.
   - V ≠ {0} because v ≠ 0.
   - V ≠ H because rank V ≤ 1 < rank H.
   - V is invariant because T(a·v) = (aμ)·v.
2. **H is separable and infinite-dimensional.** The hypothesis gives the subspace directly.
3. **H is not separable.** H is nontrivial, since a subsingleton space is separable. Pick x ≠ 0, let S = span{Tⁿx : n ∈ ℕ}, and let V be the closure of S.
   - V is closed and contains x = T⁰x, so V ≠ {0}.
   - T maps S into S, because T(Tⁿx) = Tⁿ⁺¹x. T is continuous, so it also maps V into V.
   - S is the span of a countable set, so it is separable. V, the closure of S, therefore lies inside the closure of a countable set. If V = H, then H would be separable, which contradicts the case assumption.
4. **Converse.** If H is infinite-dimensional, its rank is at least ℵ₀ > 1. So the Result, applied to separable infinite-dimensional spaces, gives back the hypothesis. The Result is therefore equivalent to the hypothesis.

## Why the hypothesis is needed
Steps 1 and 3 hold without the hypothesis. Step 2 is exactly the invariant subspace problem for separable infinite-dimensional Hilbert spaces, which is open. Step 4 shows that the Result implies the hypothesis. A proof of the Result without the hypothesis would therefore solve that open problem.

```lean
def Result : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    1 < Module.rank ℂ H →
    ∀ T : H →L[ℂ] H,
      ∃ V : Submodule ℂ H,
        IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** In Lean, `1 < Module.rank ℂ H` means exactly "dimension at least 2", and the English allows finite-dimensional, separable and non-separable spaces, as the Lean does. Lean fixes `H : Type` in universe 0, but that changes nothing here. The English promises nothing more than the Lean states.
- **Not from the wild part.** The Result only adds two standard cases to the hypothesis:
  - Finite dimension: a complex operator has an eigenvector, and its span works.
  - Non-separable space: the closed span of the orbit {Tⁿx} of any nonzero x is separable, so it is a proper invariant subspace. Wikipedia gives this argument for exactly this case.
  
  The only hard case, separable and infinite-dimensional, is the hypothesis itself, used once with no further work. The proof's own step 4 shows the Result is equivalent to the hypothesis. That makes it a restatement of the hypothesis. It produces no new consequence.
- **Known.** Literature on the problem usually states it only for separable infinite-dimensional spaces, because the other cases are settled. Wikipedia covers both settled cases. Enflo's 2023 preprint claiming a proof is still not accepted, but that has no bearing on this verdict.
- **Verdict:** not worth keeping.

Search: "invariant subspace problem non-separable Hilbert space trivial cyclic subspace finite-dimensional eigenvector".

Sources:
- [Invariant subspace problem – Wikipedia](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
- [MathWorld: Invariant Subspace Problem](https://mathworld.wolfram.com/InvariantSubspaceProblem.html)
- [arXiv 2306.17023](https://arxiv.org/pdf/2306.17023)
- [arXiv 0909.1847](https://arxiv.org/pdf/0909.1847)
