# In a one-state real closed universe, overlaps are reciprocal and their complex squares equal the product of the norms

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [022-in-a-one-state-real-closed-universe-overlaps-are-reciprocal-try3.lean](022-in-a-one-state-real-closed-universe-overlaps-are-reciprocal-try3.lean)

## Result

Take any two closed-universe preparations a and b. Their full nonperturbative overlap has two properties:

- **Reciprocity:** G(a,b) = G(b,a). The amplitude from a to b equals the amplitude from b to a. Hermiticity alone only gives G(b,a) = conj G(a,b).
- **Phase-free saturation:** G(a,b)² = G(a,a)·G(b,b). The left side is the complex square, not the squared modulus. So every overlap is the real number +√(G(a,a)G(b,b)) or -√(G(a,a)G(b,b)), with no phase.

The hypothesis has two clauses: the space is one-dimensional (clause ii) and it is real (clause iii). One-dimensionality alone does not give this result. A complex one-dimensional universe can have G(0,1) = -i. Then G(0,1) ≠ G(1,0), and G(0,1)² = -1 while G(0,0)G(1,1) = 1. So the result depends on the realness clause. It turns that clause into a statement about measurable overlaps: the inner product of the closed universe is symmetric, and each overlap is ±√(G(a,a)G(b,b)).

## How it follows from the hypothesis

1. G is positive semidefinite on the family (a, b), so the 2×2 Gram matrix is Hermitian. This gives conj G(b,a) = G(a,b), and it makes G(a,a) and G(b,b) real.
2. A 2×2 matrix over a field with rank ≤ 1 has determinant 0. If the determinant were nonzero, the matrix would be invertible and have rank 2. Applying this to the complex Gram matrix (clause ii) gives G(a,a)G(b,b) = G(a,b)G(b,a).
3. Applying the same lemma to the real Gram matrix Re G (clause iii) gives Re G(a,a)·Re G(b,b) = Re G(a,b)·Re G(b,a).
4. Take the real part of step 2 and use steps 1 and 3. Everything cancels except Im G(a,b)·(-Im G(a,b)) = 0. So Im G(a,b) = 0.
5. G(b,a) is the conjugate of G(a,b), which is now real. So G(b,a) = G(a,b).
6. Substituting step 5 into step 2 gives G(a,b)² = G(a,a)G(b,b).

## Why the hypothesis is needed

Take the world whose perturbative inner product is the Kronecker delta and whose nonperturbative kernel is G(a,b) = v_a·conj(v_b), with v_0 = 1 and v_a = i for a ≠ 0. This world satisfies all the World axioms. Every Gram matrix it produces has complex rank at most 1, so the "one state" part of the claim holds. But G(0,1) = -i, so G(0,1)² = -1 ≠ 1 = G(0,0)G(1,1), and the Result fails. Only the realness part of the hypothesis rules this world out.

```lean
/-- Nonperturbative overlaps between closed-universe preparations are reciprocal
  (amplitude from `a` to `b` equals that from `b` to `a`), and the complex square of
  every overlap equals the product of the two norms (no phase survives). -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b = w.G b a ∧ w.G a b ^ 2 = w.G a a * w.G b b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as `Result`: G(a,b) = G(b,a) and G(a,b)² = G(a,a)·G(b,b) for every pair of preparations. The extra remark that every overlap is ±√(G(a,a)G(b,b)) adds nothing new. It follows because the Gram matrix is positive semidefinite, so the diagonal entries are real and non-negative.

- **FROM_WILD.** `Result` is just clause (iii) of the hypothesis applied to two states. Clause (iii) says every Gram matrix of the realified inner product has rank ≤ 1, meaning every state is a real multiple of one fixed state ψ. Write state a as c_a·ψ with c_a real. Then G(a,b) = c_a·c_b·‖ψ‖², which is real and symmetric, and G(a,b)² = G(a,a)·G(b,b). That is the whole `Result`.
  - The Lean proof does the same thing: it takes k = 2 and uses that a rank-≤1 2×2 matrix has determinant 0. That is basic linear algebra, not physics.
  - Clause (i) of the hypothesis is never used.
  - The `notAlways` counterexample only shows that you need clause (iii) and not just clause (ii). Clause (iii) is the hypothesis's own definition of "real", so `Result` restates it as overlaps.
  - The physically "wild" part, that wormholes collapse the Hilbert space to one dimension, does no work beyond that definition.
  - The claim that this turns realness into a statement about measurable overlaps is overstated. In a one-state universe, the HUZ paper itself argues these overlaps are not operationally measurable from outside.

- **NOVELTY.** This is standard in the baby-universe / α-state picture. Within a fixed α-sector, the overlap factorizes as ⟨Ψ_a|Ψ_b⟩ = Z_α[a]·Z_α[b]*. In HUZ's setting, the path-integral sources are real (CRT/reality conditions), which makes Z_α real. Together these give exactly reciprocity and G(a,b)² = G(a,a)·G(b,b). HUZ use this structure when they say the Hilbert space is "one-dimensional and real".
  - Search run: "Harlow Usatyuk Zhao closed universe one-dimensional Hilbert space real overlaps factorize alpha state". It found the HUZ paper and follow-ups, but no separate statement of this result. I'm calling it KNOWN because it is the Cauchy–Schwarz equality case for real one-dimensional spaces, which HUZ's "real one-dimensional" already implies.
- **Verdict:** don't keep it. It is a restatement of clause (iii) using textbook linear algebra.

Sources:
- [arXiv 2501.02359v2 (HUZ)](https://arxiv.org/html/2501.02359v2)
- [JHEP02(2026)108](https://link.springer.com/article/10.1007/JHEP02(2026)108)
- [alphaxiv summary](https://alphaxiv.org/overview/2501.02359v2)
- [arXiv 2503.09681](https://arxiv.org/html/2503.09681v1)
- [arXiv 2602.03835](https://arxiv.org/pdf/2602.03835)
- [Quanta Magazine](https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/?id=1)
