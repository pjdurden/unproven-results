# The invariant subspace property for every complex Hilbert space of dimension at least 2

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [051-the-invariant-subspace-property-for-every-complex-hilbert-sp-try1.lean](051-the-invariant-subspace-property-for-every-complex-hilbert-sp-try1.lean)

## Result
Take any complex Hilbert space H whose dimension is at least 2. H may be finite- or infinite-dimensional, and separable or not. Then every bounded linear operator T on H has a closed subspace V that T maps into itself, with V different from {0} and from H.

## How it follows from the hypothesis
1. **Finite-dimensional H.** Dimension at least 2 makes H nontrivial. ℂ is algebraically closed, so T has an eigenvalue μ and an eigenvector v ≠ 0. Let V = ℂ·v. V is finite-dimensional, so it is closed. V ≠ {0} because v ≠ 0. V ≠ H because rank(V) ≤ #{v} = 1 < rank(H). V is invariant because T(a·v) = a·μ·v.
2. **Infinite-dimensional, separable H.** This is exactly the hypothesis.
3. **Non-separable H.** H is nontrivial, since a space with one point is separable. Pick x ≠ 0 and let V be the closure of span{Tⁿx : n ∈ ℕ}.
   - V ≠ {0} because x = T⁰x lies in V.
   - V is invariant. T sends each generator Tⁿx to Tⁿ⁺¹x, so it maps the span into itself. Since T is continuous, it maps the closure into the closure.
   - V ≠ H. V is the closure of the span of a countable set, so it is separable. If V were H, then H would be separable, which contradicts the assumption.
4. These three cases cover every H, which gives `main`. For the converse (`reverse`), note that an infinite-dimensional space has rank at least ℵ₀ > 1, so the Result applies to every space the hypothesis covers. The Result is therefore equivalent to the hypothesis.

## Why the hypothesis is needed
Steps 1 and 3 are elementary. Step 2 is the open invariant subspace problem on separable Hilbert space. The `reverse` theorem shows that the Result implies the Hypothesis, so proving the Result outright would solve that problem. The wild claim is therefore what makes the Result true. What the extra work adds is that separability, the restriction that looks essential, can be dropped: the separable infinite-dimensional case is the only one where anything hard happens.

```lean
/-- Every bounded operator on any complex Hilbert space of dimension at least 2
(finite or infinite, separable or not) has a nontrivial closed invariant subspace. -/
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
- **Match.** In the Lean statement, `1 < Module.rank ℂ H` covers every complex Hilbert space of dimension at least 2, whether finite or infinite and separable or not. That is what the English says, and the English claims nothing beyond it.
- **From the wild part.** The proof uses the hypothesis only in the separable infinite-dimensional case, and there it is applied directly. The other two cases are textbook facts. In finite dimensions an eigenvector exists because ℂ is algebraically closed. In a non-separable space, the closed span of the orbit {Tⁿx} is a separable, so proper, invariant subspace. The `reverse` direction proves that the Result is equivalent to the Hypothesis, so the Result is the open problem restated over a wider class of spaces. It adds no consequence. The rules say to answer NO for a restatement, and this is one.
- **Novelty.** The extension is folklore and is the reason the problem is always stated for separable infinite-dimensional spaces. The Wikipedia article gives both arguments. For finite dimensions it says "every operator admits an eigenvector, so it has a 1-dimensional invariant subspace". For non-separable spaces it says "The conjecture is true if the Hilbert space H is not separable", because "the norm closure of the linear orbit [x] is separable". Source: https://en.wikipedia.org/wiki/Invariant_subspace_problem
- **Verdict.** Not worth keeping. The Result is known to be equivalent to the hypothesis, and the only work beyond the hypothesis is a standard remark already in the source the hypothesis cites.
