# If black holes destroy information, two perfectly distinguishable infalling states must leave overlapping radiation

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [043-if-black-holes-destroy-information-two-perfectly-distinguish-try2.lean](043-if-black-holes-destroy-information-two-perfectly-distinguish-try2.lean)

## Result
Assume the evaporation map turns at least one pure state into a mixed one. Then there are two unit vectors φ and χ that are orthogonal (⟨φ|χ⟩ = 0). They describe infalling configurations that a measurement can tell apart with certainty. Their final radiation states are ρ_φ = evap(|φ⟩⟨φ|) and ρ_χ = evap(|χ⟩⟨χ|). These have nonzero Hilbert–Schmidt overlap: Tr(ρ_φ ρ_χ) ≠ 0. For density matrices, a nonzero overlap means the supports are not orthogonal. So no measurement on the radiation can tell these two states apart with certainty.

This is not the same as the hypothesis. The hypothesis only says that one state, ψ, loses purity. The pair (φ, χ) found here does not have to include ψ, and in general it cannot be found by looking only at pairs that contain ψ.

## How it follows from the hypothesis
Suppose the opposite: every orthogonal pair of pure states gives radiation states with zero overlap. Take ψ with ⟨ψ|ψ⟩ = 1 and purity Tr(evap(|ψ⟩⟨ψ|)²) < 1.

1. **Diagonalise.** P_ψ = |ψ⟩⟨ψ| is positive semidefinite, so it is Hermitian. The spectral theorem gives a unitary U and real numbers d_i with P_ψ = U diag(d) U†. Let u_i be the columns of U. Then:
   - P_ψ = Σ_i d_i P_{u_i}.
   - The u_i are orthonormal, because U†U = 1.
   - Σ_i P_{u_i} = UU† = 1.
2. **Images of the basis states.** Let ρ_i = evap(P_{u_i}). Each ρ_i is positive semidefinite with trace 1, by positivity and trace preservation. For i ≠ j, Tr(ρ_i ρ_j) = 0 by the assumption we are contradicting.
3. **Purity is at most 1.** Every positive semidefinite ρ satisfies Tr(ρ²) ≤ (Tr ρ)². To prove this, apply det ≥ 0 to each 2×2 principal submatrix, which gives |ρ_jk|² ≤ ρ_jj ρ_kk, and sum over j and k. So Tr(ρ_i²) ≤ 1 for every i.
4. **Weighted sums.** If Tr(X_i X_j) = 0 for i ≠ j, then Tr((Σ d_i X_i)²) = Σ d_i² Tr(X_i²).
5. **Each ρ_i is pure.** Let S = evap(1) = Σ_i ρ_i.
   - By step 4, Tr(S²) = Σ_i Tr(ρ_i²).
   - Since S is Hermitian, Tr(S²) ≥ Σ_j (S_jj)².
   - Since Tr S = n, the inequality Σ_j (S_jj − 1)² ≥ 0 gives Σ_j (S_jj)² ≥ n.
   - So Σ_i Tr(ρ_i²) ≥ n. Together with step 3, every Tr(ρ_i²) equals 1.
6. **Contradiction.** By linearity, evap(P_ψ) = Σ d_i ρ_i. Steps 4 and 5 then give purity(evap(P_ψ)) = Σ d_i². The same computation on the input side gives Σ d_i² = Tr(P_ψ²) = ⟨ψ|ψ⟩² = 1. This contradicts purity < 1.

## Why the hypothesis is needed
Take the identity evolution on a qubit, which is unitary and loses no information. For any φ and χ, Tr(P_φ P_χ) = |⟨φ|χ⟩|². This is zero whenever φ and χ are orthogonal, so orthogonal inputs always give radiation with zero overlap, and the Result fails. Steps 1 to 6 are where the loss of purity forces the overlap.

```lean
open Matrix
open scoped ComplexOrder

/-- Two orthogonal (perfectly distinguishable) normalised pure infalling states
whose final radiation states have nonzero Hilbert-Schmidt overlap `Tr(ρσ)`. -/
def Result (w : World) : Prop :=
  ∃ φ χ : Fin w.n → ℂ, star φ ⬝ᵥ φ = 1 ∧ star χ ⬝ᵥ χ = 1 ∧ star φ ⬝ᵥ χ = 0 ∧
    (w.evap (pureState φ) * w.evap (pureState χ)).trace ≠ 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The formal Result has two orthonormal pure inputs φ and χ whose images have Tr(ρ_φ ρ_χ) ≠ 0. That part of the English matches, and so does the reading that no measurement can tell the two apart with certainty. But the English goes further. It says the pair "does not have to include ψ" and "in general cannot be found by looking only at pairs that contain ψ." Result does not formalise that, and Lean never checked it. It is probably true: if only the pairs (ψ, u_j) are forced to be orthogonal, ρ_ψ can still be mixed. But it is an extra claim with no proof, so the English says more than Result.
- **FROM_WILD.** Result is pure linear algebra: the contrapositive of "a positive, trace-preserving map on M_n that sends every orthogonal pair of pure states to orthogonally supported outputs is purity-preserving." The proof only does dimension counting: n mutually orthogonal unit-trace positive matrices in dimension n must each have rank 1. That is the finite-dimensional, one-direction Uhlhorn/Wigner fact. Orthogonality-preserving maps on pure states are unitary or antiunitary conjugations; for maps that are bijective and preserve orthogonality both ways this is Uhlhorn's theorem, and for 3 ≤ n < ∞ a one-direction version holds. The "wild" content of the hypothesis is only "the map is not purity-preserving," which is the model's definition of information loss. Turning that into "perfect distinguishability is lost" is a restatement of what information loss means, as in Hawking 1976 and Banks–Peskin–Susskind. It is not a new consequence of black-hole physics. Nothing about gravity, horizons or evaporation is used, so the depolarising qubit would serve equally well.
- **NOVELTY.** One standard search on orthogonality-preserving positive, trace-preserving maps and Uhlhorn/Wigner turned up: [Šemrl, Wigner symmetries and Gleason's theorem](https://arxiv.org/pdf/2106.06182) (Uhlhorn's theorem, including the finite-dimension one-direction version); [arXiv:1302.3356](https://arxiv.org/pdf/1302.3356) (positive, trace-preserving maps that preserve orthogonality reduce to Uhlhorn → unitary or antiunitary); and [arXiv:1602.04968](https://arxiv.org/pdf/1602.04968v2) (a positive, trace-preserving map has a positive inverse exactly when it has the Wigner form). The excerpts I saw do not state the exact "orthogonality-preserving ⇒ purity-preserving" direction proved here. That direction is an easy corollary of these results and is standard folklore about "information loss = loss of distinguishability." Background on the hypothesis: [Unruh & Wald 2017](https://arxiv.org/abs/1703.02140).
- **Verdict:** not worth keeping. It is a textbook-level linear-algebra contrapositive dressed up as black-hole physics, and the English adds an unproved claim.
