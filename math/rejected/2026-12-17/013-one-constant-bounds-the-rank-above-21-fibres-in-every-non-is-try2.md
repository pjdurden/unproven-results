# One constant bounds the rank-above-21 fibres in every non-isotrivial family y² = x³ + A(t)x + B(t)

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [013-one-constant-bounds-the-rank-above-21-fibres-in-every-non-is-try2.lean](013-one-constant-bounds-the-rank-above-21-fibres-in-every-non-is-try2.lean)

## Result

There is one natural number N with the following property. Take any polynomials A(t), B(t) ∈ ℚ[t] such that A³ and B² are linearly independent over ℚ. This is the same as saying the family y² = x³ + A(t)x + B(t) has non-constant j-invariant. Then at most N·(3·deg A + 2·deg B) parameters t ∈ ℚ give an elliptic fibre E_t whose Mordell–Weil rank is greater than 21.

So the same N works for every non-isotrivial polynomial family, whatever its degree. The number of exceptional fibres grows at most linearly in the degrees.

## How it follows from the hypothesis

1. The hypothesis gives a finite list S of curves. Every elliptic curve of rank greater than 21 is ℚ-isomorphic to a curve on this list. Set N = |S|.
2. Define κ(E) = c₄(E)³ / Δ(E) as a rational number, with division by zero allowed. A change of variables multiplies c₄ by u⁻⁴ and Δ by u⁻¹², so κ is unchanged (`kappa_smul`). No ellipticity assumption is needed here.
3. For the fibre E_t we have c₄ = −48·A(t) and Δ = −16·(4A(t)³ + 27B(t)²) (`fam_c₄`, `fam_Δ`).
4. Take an exceptional elliptic fibre E_t. By step 1, E_t = C • E for some E ∈ S. By step 2, κ(E_t) = κ(E). Since Δ(E_t) ≠ 0, step 3 turns this into the equation (64k − 110592)A(t)³ + 432k·B(t)² = 0, where k = κ(E). So t is a root of the polynomial P_k = (64k − 110592)•A³ + (432k)•B².
5. P_k is never the zero polynomial. By linear independence, P_k = 0 would force 432k = 0, so k = 0. The other coefficient would then be −110592, which is not 0 (`jPoly_ne_zero`).
6. deg P_k ≤ 3·deg A + 2·deg B (`jPoly_natDegree`), so P_k has at most that many roots.
7. Let T be the union, over E ∈ S, of the root sets of P_{κ(E)}. It contains every exceptional t, and |T| ≤ |S|·(3·deg A + 2·deg B).

## Why the hypothesis is needed

Without the hypothesis, nobody can rule out a single family having infinitely many rational fibres of rank above 21. Even less is known about a bound that holds for all families at once. The Lean proof gets uniformity across families from one source: the hypothesis's single finite list S. That list fixes in advance the finitely many values of the invariant κ that any exceptional fibre in any family can take. Each family then meets each of these values at only a bounded number of parameters, because the invariant is non-constant along the family.

```lean
/-- The short Weierstrass curve `y² = x³ + a x + b`. -/
def shortW (a b : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- The fibre at `t` of the one-parameter family `y² = x³ + A(t) x + B(t)`. -/
def fam (A B : Polynomial ℚ) (t : ℚ) : WeierstrassCurve ℚ :=
  shortW (A.eval t) (B.eval t)

/-- A single constant `N` such that every polynomial family `y² = x³ + A(t) x + B(t)` with
`A³, B²` linearly independent over `ℚ` (non-constant `j`-invariant) has at most
`N * (3 deg A + 2 deg B)` rational parameters `t` whose elliptic fibre has rank above 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ A B : Polynomial ℚ,
    (∀ s r : ℚ, s • A ^ 3 + r • B ^ 2 = 0 → s = 0 ∧ r = 0) →
    ∃ T : Finset ℚ, T.card ≤ N * (3 * A.natDegree + 2 * B.natDegree) ∧
      ∀ t : ℚ, (fam A B t).IsElliptic → (21 : Cardinal) < mwRank (fam A B t) → t ∈ T
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English statement says exactly what Result says. The Lean condition "s•A³ + r•B² = 0 implies s = r = 0" forces A ≠ 0 and B ≠ 0, and it says A³/B² is not constant. That is exactly a non-constant j-invariant. The bound N·(3 deg A + 2 deg B), the restriction to elliptic fibres and the strict "rank > 21" all match. The English claims nothing extra.
- **From the wild part: no.** Result does need the finiteness in the hypothesis. Nobody can currently prove, without it, that even one non-isotrivial family has only finitely many fibres of rank above 21. But Result is just the hypothesis applied to fibres of polynomial families, and the only extra work is routine:
  - The finite list S gives finitely many j-invariants. The proof uses κ = c₄³/Δ, which is j up to scaling.
  - A non-constant j(t) takes each value at no more than (3 deg A + 2 deg B) values of t.
  - The "uniformity across all families" is not new content. It is the size of S, |S|, multiplied by a root count. A hostile referee would call this an immediate corollary of the hypothesis. Nothing wild happens in the argument after the hypothesis is used.
  - Result is also much weaker than the hypothesis. It says nothing about isotrivial families or about curves outside these short polynomial families. It even gives up the main point: if each family has finitely many exceptional fibres, the ranks are still not uniformly bounded.
  - The rubric says to answer NO for a special case or a trivial use of the hypothesis, so the answer is NO.
- **Novelty.** I ran one search, about the Park–Poonen–Voight–Wood heuristic with one-parameter or non-isotrivial families. It found the source paper (arXiv 1602.01431), Poonen's ICM 2018 survey and related slides. None of them states this exact corollary, so the answer is NOT FOUND. Still, the step from "finitely many curves" to "finitely many fibres per non-isotrivial family" is folklore. The paper itself discusses parametric families in a different direction: it says the heuristic would need refining to predict ranks within families such as Elkies' family of rank ≥ 19.
- **Verdict.** I would not keep it. It is formally correct but adds essentially nothing beyond the hypothesis.

Sources:
- [arXiv 1602.01431 (PPVW)](https://arxiv.org/abs/1602.01431)
- [ar5iv HTML version](https://ar5iv.arxiv.org/html/1602.01431)
- [JEMS version](https://ems.press/journals/jems/articles/16228?na)
- [Poonen ICM 2018](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
