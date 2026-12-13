# No frustrated triangles: overlap signs of closed-universe states are balanced

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [022-no-frustrated-triangles-overlap-signs-of-closed-universe-sta-try2.lean](022-no-frustrated-triangles-overlap-signs-of-closed-universe-sta-try2.lean)

## Result
Take any three preparations a, b, c of the closed universe. Multiply the real parts of their nonperturbative overlaps around the triangle:

Re G(a,b) · Re G(b,c) · Re G(c,a).

This product is never negative. So no triangle of preparations has an odd number of negative overlaps, and three states can never be pairwise anti-aligned. In graph-theory terms, the sign pattern of the overlaps is balanced: it has no frustration.

In an ordinary Hilbert space this fails, even in a real one. The three real states (1,0), (-1,2), (-1,-2) have pairwise negative overlaps. Complex one-dimensionality alone does not rule it out either. The one-dimensional states 1, ω, ω² (ω a primitive cube root of unity) have all three Re-overlaps equal to -1/2.

## How it follows from the hypothesis
1. **Hermiticity.** Every Gram matrix is positive semidefinite, hence Hermitian. Applied to the pair (a, b), this gives Re G(a,b) = Re G(b,a), so the real Gram matrix is symmetric (`re_symm`).
2. **Nonnegative norms.** The 1×1 Gram matrix of a single preparation is positive semidefinite, so Re G(a,a) ≥ 0 (`diag_re_nonneg`).
3. **Determinants vanish.** The reality clause says every real Gram matrix has rank at most 1. An n×n matrix with n ≥ 2 and rank ≤ 1 cannot be invertible, so its determinant is 0 (`det_eq_zero_of_rank_le_one`).
4. **2×2 minors.** Applying step 3 to each pair gives Re G(a,a) Re G(b,b) = Re G(a,b) Re G(b,a) (`minor2`).
5. **3×3 determinant.** Expand the 3×3 real Gram determinant of (a, b, c). Then substitute the symmetries from step 1 and the three minor relations from step 4. Call the off-diagonal overlaps x, y, z and the norms p, q, r. The determinant becomes 2(xyz - pqr), so its vanishing gives xyz = pqr. The proof writes this out as an explicit `linear_combination` (`alg`).
6. **Sign.** By step 2, pqr ≥ 0, so the triangle product xyz is nonnegative.

## Why the hypothesis is needed
Take a world whose nonperturbative inner product comes from three real feature vectors in a two-dimensional space: (1,0), (-1,2) and (-1,-2) (`trineVec`). This inner product is positive semidefinite, and the world keeps the perturbative structure. Around the triangle (0,1,2) the overlaps are -1, -3 and -1. Their product is -3 < 0, so Result fails (`needs`).

The reality clause is essential to the argument. The ω example above has complex rank one but still has a frustrated triangle. So it is the "real" part of the claim that removes frustration.

```lean
/-- Balance of closed-universe overlaps: around every triangle of preparations the
  product of the real parts of the nonperturbative overlaps is nonnegative, so no
  triangle carries an odd number of negative overlaps. -/
def Result (w : World) : Prop :=
  ∀ a b c : ℕ, 0 ≤ (w.G a b).re * (w.G b c).re * (w.G c a).re
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict: don't keep this.** It is a near-trivial corollary of the "real" clause, and the English summary claims more than the Lean `Result` proves.

**1. MATCH (NO).**
- `Result` only proves that Re G(a,b) · Re G(b,c) · Re G(c,a) ≥ 0.
- The English goes further: it says "no triangle has an odd number of negative overlaps" and that the sign pattern is "balanced". A nonnegative product does not give you that when one overlap is zero. For example, overlaps (−1, 0, +1) give a product of 0, which satisfies `Result`, yet the triangle has exactly one negative overlap.
- The stronger statement does hold under the Hypothesis, because Re G is a rank-1 symmetric matrix of the form λ·u·uᵀ with λ ≥ 0. But that is not what `Result` states, so the English overclaims.
- The paragraphs on the trine example and on ω are commentary. They don't affect the formal content.

**2. FROM_WILD (NO).**
- Only clause (iii) does any work: every real Gram matrix has rank ≤ 1. Add the positive semidefinite assumption from the modelling, and standard linear algebra gives Re G(a,b) = λ·u_a·u_b with λ ≥ 0. The triangle product is then λ³·u_a²·u_b²·u_c² ≥ 0. That is one line of algebra.
- So `Result` just restates "Re G factorizes as a rank-1 PSD matrix" in sign form. The 3×3 determinant argument (det = 2(xyz − pqr)) is a longer route to the same fact.
- Nothing about wormholes, the gravitational path integral or closed universes enters, beyond assuming the rank-1 real Gram structure directly.
- The physical meaning is also doubtful. In Harlow–Usatyuk–Zhao, the fundamental Hilbert space is one-dimensional. A state's overall sign or phase there has no physical meaning: it is a gauge choice, tied to the CRT symmetry the paper treats as a gauge symmetry. So whether a triangle is "frustrated" or not says nothing observable.
- It is a special case of the hypothesis, decorated to look like a new result.

**3. NOVELTY (NOT FOUND).**
- I ran one standard web search. It found HUZ ([arXiv 2501.02359](https://arxiv.org/html/2501.02359v2), [JHEP](https://link.springer.com/article/10.1007/JHEP02(2026)108)), a [follow-up paper (arXiv 2512.17993)](https://arxiv.org/pdf/2512.17993), [AlphaXiv overview](https://alphaxiv.org/overview/2501.02359v2) and [Quanta coverage](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/). None of them states a sign-balance or no-frustration result for overlaps.
- The search confirms what HUZ actually claim: the space is one-dimensional and real, and the realness comes from CRT acting as a gauge symmetry.
- The mathematics is standard. A rank-1 real Gram matrix of the form ε_a·ε_b is the textbook signature of a balanced signed graph (Harary). So it is "not found" only in the sense that nobody bothered to write it down.
