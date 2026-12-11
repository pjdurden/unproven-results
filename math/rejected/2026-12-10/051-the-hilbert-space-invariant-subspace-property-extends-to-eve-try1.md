# The Hilbert-space invariant subspace property extends to every complex Hilbert space of dimension at least 2

- Hypothesis: #51 Invariant subspaces on Hilbert space always exist ([file](../../hypotheses/051-invariant-subspaces-on-hilbert-space-always-exist.md), [Lean](../../formal/H051.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [051-the-hilbert-space-invariant-subspace-property-extends-to-eve-try1.lean](051-the-hilbert-space-invariant-subspace-property-extends-to-eve-try1.lean)

## Result
Let H be any complex Hilbert space of dimension greater than 1. H can be finite-dimensional, separable infinite-dimensional, or non-separable. Then every bounded linear operator T on H has a closed invariant subspace V with {0} ≠ V ≠ H.

So the separable infinite-dimensional case is the only one that matters. Once that case holds, the property holds in every dimension and for every cardinality of Hilbert space.

## How it follows from the hypothesis
1. Split the proof into three cases: H is finite-dimensional, H is separable and infinite-dimensional, or H is not separable.
2. **Finite-dimensional case** (`isp_finite_case`).
   - H is nontrivial because its rank is greater than 1.
   - ℂ is algebraically closed, so T has an eigenvalue μ and an eigenvector v ≠ 0.
   - Take V = span{v}. It is closed because it is finite-dimensional, and it is nonzero because v ≠ 0.
   - V ≠ H because rank V ≤ 1 < rank H.
   - V is invariant: T(a v) = (a μ) v.
3. **Separable infinite-dimensional case.** This is exactly the Hypothesis.
4. **Non-separable case** (`isp_nonsep_case`).
   - H is nonzero, because a space equal to {0} is separable. Pick x ≠ 0.
   - Let S be the span of the orbit {Tⁿx : n ∈ ℕ}. Then T maps S into S.
   - Let V be the closure of S. V is closed and contains x, so V ≠ {0}.
   - T maps V into V. The preimage under T of the closure of S is a closed set that contains S, so it contains V.
   - S is the span of a countable set, so it is separable, and therefore V is separable. If V = H, then H would be separable, which contradicts the case assumption. So V ≠ H.
5. **Converse** (`reverse`). An infinite-dimensional space has rank at least ℵ₀ > 1, so the Hypothesis is the special case of the Result for separable infinite-dimensional spaces. The Result is therefore equivalent to the Hypothesis.

## Why the hypothesis is needed
The Result includes the separable infinite-dimensional case word for word. So any proof of the Result would also settle the invariant subspace problem on Hilbert space, which is still open. The finite-dimensional and non-separable cases are proved here without the Hypothesis. The only remaining case is exactly what the Hypothesis asserts.

```lean
/-- Every bounded operator on any complex Hilbert space of dimension greater than one
has a nontrivial closed invariant subspace. -/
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
- **MATCH:** The English matches the Lean. `1 < Module.rank ℂ H` means the Hamel dimension is at least 2. That covers the finite-dimensional, separable and non-separable cases, which is what the English says. The English also claims the Result is equivalent to the Hypothesis. That is true, and it doesn't claim anything beyond what the Result says.
- **FROM_WILD:** NO. The Result just restates the Hypothesis with two folklore cases added:
  - Finite-dimensional case: an eigenvector exists because ℂ is algebraically closed.
  - Non-separable case: the closed span of the orbit {Tⁿx} is separable, so it is a proper invariant subspace.
  
  The proof's own converse step shows Result ⇔ Hypothesis. The Hypothesis is used only by plugging it in for the one case it covers word for word. Nothing new follows from the wild part. The invariant subspace problem is stated for separable infinite-dimensional spaces precisely because the other cases are trivial. A restatement or special case counts as NO under the rules.
- **NOVELTY:** KNOWN. Wikipedia's "Invariant subspace problem" article lists both reductions as settled special cases. For finite dimensions it says every complex operator has an eigenvector. For non-separable spaces it says the norm closure of the linear orbit of a nonzero vector is separable, so it is a proper invariant subspace. Source: https://en.wikipedia.org/wiki/Invariant_subspace_problem
- **Verdict:** Not worth keeping. It's a correct formalization of a textbook remark that the problem only matters in the separable infinite-dimensional case. It adds no mathematical content beyond the Hypothesis itself.
