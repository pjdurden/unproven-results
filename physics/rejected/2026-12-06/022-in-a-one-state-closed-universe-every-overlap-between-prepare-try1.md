# In a one-state closed universe, every overlap between prepared states is real and saturates Cauchy–Schwarz

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [022-in-a-one-state-closed-universe-every-overlap-between-prepare-try1.lean](022-in-a-one-state-closed-universe-every-overlap-between-prepare-try1.lean)

## Result
For every two preparations `a, b` of the closed universe, the nonperturbative overlap `G a b` is a real number, and it saturates the Cauchy–Schwarz bound exactly:

`Im G(a,b) = 0` and `G(a,b)² = G(a,a) · G(b,b)`.

So the path integral cannot produce a relative phase between any two preparations, and any two prepared states with nonzero norm have normalized transition probability exactly 1. Given that a closed universe is in one of them, the gravitational inner product says it is in the other with certainty. No interference phase can be detected between any two ways of preparing the universe.

## How it follows from the hypothesis
1. **Rank at most 1 forces a zero determinant for any 2×2 Gram matrix.** If `det M ≠ 0`, then `M` is invertible, so its rank is `2`, which contradicts rank ≤ 1. This works over any field (`det_zero_of_rank_le_one`).
2. **Hermiticity.** Positive semidefiniteness of the path-integral Gram matrix makes it Hermitian. So `G b a = conj(G a b)`, and the diagonal entries `G a a` and `G b b` have zero imaginary part (`G_herm`).
3. **Two determinant identities.** Apply step 1 to the family `![a, b]` twice:
   - The complex Gram matrix (the complex-dimension ≤ 1 part of the hypothesis) gives `G_aa G_bb − G_ab G_ba = 0`. Its real part is `α β − p² − q² = 0`, where `α = G_aa`, `β = G_bb` and `G_ab = p + i q`.
   - The real Gram matrix (the "real" part of the hypothesis) gives `α β − p² = 0`.
4. **Subtracting the two identities** gives `q² = 0`, so `q = Im G_ab = 0`. This is an exact `linear_combination`.
5. **Squaring.** With `q = 0` and real diagonals, the real part of `G_ab² = G_aa G_bb` follows from the second determinant identity, and the imaginary part is `0 = 0` (`core`, then `main` instantiates `f = ![a, b]`).

## Why the hypothesis is needed
Complex one-dimensionality alone only gives `|G_ab|² = G_aa G_bb`. A rank-1 Gram matrix can still carry a relative phase. In the world whose nonperturbative inner product comes from the feature vector `phaseVec` (state 0 is `1`, every other state is `i`), `G 0 1 = 1 · conj(i) = −i`. That overlap has imaginary part `−1`, so the Result fails (`needs`). The reality clause of the hypothesis is what removes this phase, through the second determinant identity.

```lean
/-- Every nonperturbative overlap of two prepared closed-universe states is real and
  saturates the Cauchy–Schwarz bound: `G a b ∈ ℝ` and `G a b ^ 2 = G a a * G b b`. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, (w.G a b).im = 0 ∧ w.G a b * w.G a b = w.G a a * w.G b b
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The Lean Result says only that `Im G(a,b) = 0` and `G(a,b)² = G(a,a)·G(b,b)`, which leaves G(a,b) free to be negative. A relative sign of −1 (phase π) is therefore allowed. The English claims "the path integral cannot produce a relative phase between any two preparations" and "no interference phase can be detected", and that goes further than the Result. The parts about "transition probability exactly 1" and "with certainty" are extra interpretation. The bare formula does not say them.
- **FROM_WILD fails.** The Result just restates the Lean Hypothesis for two states. For any family (a, b), the rank ≤ 1 clauses say the 2×2 minors of G and of Re G vanish. Subtracting one from the other gives (Im G_ab)² = 0, which is a few lines of linear algebra. All of the Result's content sits in how "real" was encoded (rank Re G ≤ 1). The physics behind the claim (the gravitational path integral, wormholes, the CRT gauge symmetry giving a real structure) is never used, and the perturbative fields `pert` and `pert_indep` play no part. The `notAlways` and `needs` checks only confirm that the reality clause was built in by hand.
- **NOVELTY: known.** Harlow–Usatyuk–Zhao already state that the Hilbert space is "one-dimensional and real". They explain the reality as coming from an orthogonal rather than unitary encoding map, because CRT is a gauge symmetry. If every state is a real multiple of one state, all overlaps are real and rank-1. That follows directly from the definition and is implicit in their paper. A competing prescription from Abdalla–Antonini–Iliesiu–Levine (described by Reinking–Rodriguez) gives a different dimension, so the hypothesis itself is contested.
- **Verdict:** don't keep it. The Result is a tautology given the encoding, and the English oversells it.
- **Search:** one query, "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space real inner product".

Sources:
- [arXiv 2501.02359 (HTML v2)](https://arxiv.org/html/2501.02359v2)
- [JHEP02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [AlphaXiv overview](https://alphaxiv.org/overview/2501.02359v2)
- [Reinking–Rodriguez, arXiv 2503.09681](https://pdf.arxiv.org/pdf/2503.09681)
- [Quanta Magazine](https://quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119)
