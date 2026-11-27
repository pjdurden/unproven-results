# Every closed-universe overlap squares to the product of the norms

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [022-every-closed-universe-overlap-squares-to-the-product-of-the-try1.lean](022-every-closed-universe-overlap-squares-to-the-product-of-the-try1.lean)

## Result

Take any two preparations a and b of the closed universe. Their nonperturbative overlap satisfies

  G(a,b)² = G(a,a) · G(b,b).

The square here is the plain complex square, not the modulus squared. So every overlap is a real number and saturates Cauchy–Schwarz exactly. Once two non-null preparations are normalized, their overlap is +1 or −1. Two consequences follow:
- No two preparations can be partly overlapping superpositions of each other.
- No interference phase between preparations is ever observable.

## How it follows from the hypothesis

1. **A 2×2 matrix of rank at most 1 has zero determinant.** If the determinant were nonzero, the matrix would be invertible and so have rank 2.
2. **Complex part of the hypothesis.** Apply part (ii) to the family (a, b). The complex Gram determinant then vanishes: G(a,a)G(b,b) − G(a,b)G(b,a) = 0. Its real part reads Re G_aa Re G_bb − Im G_aa Im G_bb − Re G_ab Re G_ba + Im G_ab Im G_ba = 0.
3. **Real part of the hypothesis.** Apply part (iii) to the same family. The real Gram determinant vanishes: Re G_aa Re G_bb − Re G_ab Re G_ba = 0.
4. **Hermiticity.** Positive semidefiniteness makes the Gram matrix Hermitian. This gives G_ba = conj(G_ab), so Im G_ba = −Im G_ab. It also makes the diagonal entries real: Im G_aa = Im G_bb = 0.
5. **The imaginary part vanishes.** Subtract (2) from (3) and use (4). This leaves (Im G_ab)² = 0, so Im G_ab = 0.
6. **Compare components.** The real part of G_ab² is (Re G_ab)², which equals Re G_aa Re G_bb by (3) and (4). The imaginary part is 2 Re G_ab Im G_ab = 0, which matches Im(G_aa G_bb) = 0. Together these give G_ab² = G_aa G_bb.

## Why the hypothesis is needed

The reality clause (iii) is what makes the result work. Without it, a complex one-dimensional space still allows a relative phase between preparations.

The counterexample world is the `phaseVec` world:
- State 0 has amplitude 1 and every other state has amplitude i.
- Its Gram matrices are positive semidefinite with rank at most 1.
- But G(0,1) = −i, so G(0,1)² = −1, while G(0,0)G(1,1) = 1.

So the Result fails there.

```lean
/-- Every nonperturbative overlap squares (as a complex number) to the product of the
  norms: overlaps are real and saturate Cauchy–Schwarz, so normalized overlaps are ±1. -/
def Result (w : World) : Prop :=
  ∀ a b : ℕ, w.G a b ^ 2 = w.G a a * w.G b b
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Inside the World model the English says what Result says. Positive semidefiniteness makes G(a,a) and G(b,b) real and non-negative. So G(a,b)² = G(a,a)G(b,b) forces G(a,b) to be real and to equal ±√(G(a,a)G(b,b)). The "normalized overlaps are ±1" and "no partial overlaps" readings are therefore correct. The line "no interference phase is ever observable" is interpretation, but it is a light gloss on the reality of the overlaps, not a new claim.
- **From the wild part.** The answer is NO because the Result restates the hypothesis. Parts (ii) and (iii) together say that every prepared state is a real multiple of one fixed state ψ: |a⟩ = λ_a ψ with λ_a real. That gives G(a,b) = λ_a λ_b ‖ψ‖² straight away, which is the Result. The steps the proof uses (2×2 minors vanish, Hermiticity) are routine linear algebra.
  - The converse also nearly holds. Under G_psd, the Result applied to every pair makes each Gram matrix a real signed rank-1 matrix. For three or more states, a sign pattern that is not consistent would give a negative determinant and break positive semidefiniteness. So the Result is equivalent to (ii)∧(iii) minus the non-zero clause (i).
  - The `phaseVec` counterexample only shows that "real" carries weight, which the hypothesis already states. "One-dimensional and real" is the same statement as "all overlaps are real and saturate Cauchy–Schwarz."
  - Nothing here touches the physically wild content: the path integral, wormholes, or the perturbative vs. nonperturbative gap. The fields `pert` and `pert_indep` are decorative.
- **Novelty.** What "real one-dimensional Hilbert space" means is stated directly in Harlow–Usatyuk–Zhao (arXiv:2501.02359; JHEP 02 (2026) 108), where the real structure comes from CRT being a gauge symmetry. The same claim appears in the related literature on one-dimensional, real α-sectors. The overlap identity is the textbook unpacking of that statement, so it adds nothing new.
- **Search.** One query: "Harlow Usatyuk Zhao closed universe one-dimensional real Hilbert space overlaps real". Results used: https://arxiv.org/abs/2501.02359, https://arxiv.org/html/2501.02359v2, https://link.springer.com/article/10.1007/JHEP02(2026)108, https://arxiv.org/pdf/2602.03835, https://www.quantamagazine.org/cosmic-paradox-reveals-the-awful-consequence-of-an-observer-free-universe-20251119/
- **Verdict.** Not worth keeping. It is a definitional restatement of the hypothesis.
