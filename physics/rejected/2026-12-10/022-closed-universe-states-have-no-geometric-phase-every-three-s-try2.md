# Closed-universe states have no geometric phase: every three-state overlap loop equals the product of the norms

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [022-closed-universe-states-have-no-geometric-phase-every-three-s-try2.lean](022-closed-universe-states-have-no-geometric-phase-every-three-s-try2.lean)

## Result

Pick any three closed-universe preparations a, b, c. Form the nonperturbative Bargmann invariant G(a,b)·G(b,c)·G(c,a). Its argument is the Pancharatnam geometric phase of the loop a → b → c → a. This invariant always equals the product of the three norms:

G(a,b) G(b,c) G(c,a) = G(a,a) G(b,b) G(c,c).

So every interference loop has zero geometric phase, and its magnitude takes the largest value allowed. In the semiclassical description, with infinitely many independent states, the triple product can have any phase. Its magnitude is also strictly below the product of the norms whenever the states are not all parallel.

## How it follows from the hypothesis

1. **Rank and determinant.** Take a k×k complex matrix with k ≥ 2 and rank at most 1. Its determinant is zero, because a nonzero determinant would make the matrix invertible and its rank would be k (`det_eq_zero_of_rank`).
2. **Two-state relation.** Apply clause (ii) to the family (x, y). The 2×2 Gram determinant vanishes, so G(x,x)G(y,y) = G(x,y)G(y,x) for all x and y.
3. **Hermiticity.** The 2×2 Gram matrix is positive semidefinite, so it is Hermitian, and star G(y,x) = G(x,y). Write P = G(a,b)G(b,c)G(c,a), Q = G(a,c)G(c,b)G(b,a) and d = G(a,a)G(b,b)G(c,c). Then star P = Q and star d = d.
4. **Three-state relation.** Apply clause (ii) to the family (a, b, c). The 3×3 Gram determinant vanishes. Expanding it with the rule of Sarrus gives the six-term identity h3.
5. **The algebra** (`key`):
   - Substituting step 2 into h3 gives P + Q = 2d.
   - Applying step 2 three times gives PQ = d².
   - Together these give (P − d)(Q − d) = 0.
   - If P = d, the claim holds.
   - If Q = d, then P = star Q = star d = d.

## Why the hypothesis is needed

The proof uses only the one-dimensionality, clause (ii), applied to families of two and three states. It never uses reality, clause (iii), and the result also holds in the `phaseVec` world.

Without one-dimensionality the result fails. Take a world whose G comes from two orthonormal feature vectors: preparation 0 maps to (1,0), and every other preparation maps to (0,1). This G is positive semidefinite and the perturbative sector is unchanged. But G(0,1) = 0, so for (0, 1, 2) the left side is 0 while the right side is 1.

```lean
/-- The three-state Bargmann invariant of any closed-universe preparations equals the
  product of their norms: zero geometric phase, maximal coherence. -/
def Result (w : World) : Prop :=
  ∀ a b c : ℕ, w.G a b * w.G b c * w.G c a = w.G a a * w.G b b * w.G c c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline English claim says G(a,b)G(b,c)G(c,a) = G(a,a)G(b,b)G(c,c) for all a, b, c. That is exactly what `Result` says. A few points are slightly off:
  - The prose about the semiclassical side ("any phase", "strictly below the product whenever not all parallel") is not part of `Result`. It is not proved about `pert` anywhere.
  - "Zero geometric phase" does not mean anything when some norm is 0, because the phase is then undefined.
  - Neither point adds a false formal claim, so I count it as a match.
- **FROM_WILD.** The Result only repeats clause (ii), the "complex dimension ≤ 1" part of the hypothesis, in other words.
  - A positive semidefinite Hermitian Gram matrix of rank ≤ 1 can be written as G = v v*, so G(x,y) = v_x conj(v_y). Then G(a,b)G(b,c)G(c,a) = |v_a|²|v_b|²|v_c|² follows in one line. The Sarrus/(P−d)(Q−d) argument is just a longer way to reach the same point.
  - The physical reading is empty. In a one-dimensional Hilbert space every nonzero state is the same ray, so no loop in it can pick up a Pancharatnam/Berry phase. "No geometric phase" is a restatement of "only one ray," not a new consequence.
  - The submission itself admits the reality clause (iii) is never used. The counterexample only shows that dropping rank-1 breaks the result, which is a direct restatement of the hypothesis.
  - Nothing here depends on the gravitational content: wormholes, the path integral, or the gap between perturbative and nonperturbative physics. `pert` plays no part.
- **NOVELTY.**
  - I found no paper that states "closed-universe Bargmann invariant = product of norms" for Harlow–Usatyuk–Zhao.
  - The underlying fact is textbook. Bargmann invariants are defined for pairwise non-parallel states precisely because collinear states give a trivial real, positive invariant. The rank-1 factorisation G = v v* is standard linear algebra.
  - The HUZ paper and the related literature already make the point that a one-dimensional Hilbert space has no nontrivial observables or relative phases.
  - I'm calling it KNOWN because it is an immediate corollary of known mathematics.
- **Verdict:** don't keep it. It is a decorative restatement of the hypothesis's rank-1 clause.
- Searches: "Bargmann invariant geometric phase vanishes collinear states rank one Gram matrix" and "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space geometric phase Bargmann".
- Sources:
  - [arXiv:2501.02359 (HUZ)](https://alphaxiv.org/overview/2501.02359v2)
  - [JHEP02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
  - [Quanta coverage](https://quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119)
  - [Usatyuk–Zhao, closed universes and factorization](https://arxiv.org/html/2403.13047v2)
  - [Mukunda et al., Bargmann invariants & geometric phases](https://ar5iv.labs.arxiv.org/html/1908.03325)
  - [Survey of Bargmann invariants (2026)](https://arxiv.org/html/2601.01858v1)
  - [Elementary characterization of Bargmann invariants](https://arxiv.org/pdf/2506.17132)
  - [Bargmann invariants and geometric phases, generalised connection](https://arxiv.org/pdf/quant-ph/9907080)
