# Rank above 21 occurs in only finitely many quadratic twist classes

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [013-rank-above-21-occurs-in-only-finitely-many-quadratic-twist-c-try1.lean](013-rank-above-21-occurs-in-only-finitely-many-quadratic-twist-c-try1.lean)

## Result

Take rationals a, b with a ≠ 0, b ≠ 0 and 4a³ + 27b² ≠ 0, so that j ≠ 0, 1728. For d ≠ 0, the quadratic twist of y² = x³ + ax + b by d is

E_d : y² = x³ + a d² x + b d³.

Then there is a finite set T ⊂ ℚ with this property: whenever E_d has Mordell–Weil rank greater than 21, d = t·v² for some t ∈ T and some v ∈ ℚ. In other words, the twists of rank above 21 fall into finitely many classes of ℚ*/ℚ*². Since ℚ*/ℚ*² is infinite, all but finitely many square classes of twists of any such curve have rank at most 21.

## How it follows from the hypothesis

1. Compute the invariants of the twist: c₄(E_d) = −48 a d², c₆(E_d) = −864 b d³, and Δ(E_d) = −16(4a³ + 27b²) d⁶. So E_d is elliptic whenever d ≠ 0.
2. Suppose E_d = C • E_e for some admissible change of variables C with scaling unit u. Write w = u⁻¹. Then c₄ scales by w⁴ and c₆ by w⁶. Because a and b are nonzero, we can cancel to get d² = w⁴e² and d³ = w⁶e³. Dividing the second by the first gives d = e·w², so d and e are in the same square class.
3. Apply the hypothesis to get a finite set S. For each E ∈ S whose isomorphism class contains some twist E_e, choose one such e. The finite set T is the image of S under this choice.
4. Now let d ≠ 0 with rank(E_d) > 21. By step 1, E_d is elliptic, so the hypothesis gives E ∈ S and C with E_d = C • E. So E has a chosen e with E_e = C' • E. Then E_d = (C·C'⁻¹) • E_e, and step 2 gives d = e·v² with e ∈ T.

## Why the hypothesis is needed

The Result is a statement about Mordell–Weil ranks of infinitely many curves, and nothing in Mathlib bounds or computes those ranks. Without the hypothesis, nothing rules out infinitely many square classes of twists with rank above 21. The only unconditional input is the algebra in steps 1 and 2: twists by different square classes are never ℚ-isomorphic. That turns "finitely many isomorphism classes" into "finitely many square classes".

```lean
/-- The quadratic twist by `d` of the short Weierstrass curve `y² = x³ + a x + b`,
namely `y² = x³ + a d² x + b d³`. -/
def twist (a b d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a * d ^ 2, a₆ := b * d ^ 3 }

/-- For a curve `y² = x³ + a x + b` with `j ≠ 0, 1728`, the twists of rank greater than 21
lie in finitely many square classes of `ℚ*`. -/
def Result : Prop :=
  ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∃ T : Finset ℚ, ∀ d : ℚ, d ≠ 0 → (21 : Cardinal) < mwRank (twist a b d) →
      ∃ t ∈ T, ∃ v : ℚ, d = t * v ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`. It fixes y² = x³ + ax + b with a, b ≠ 0 and nonzero discriminant, and says the twists E_d of rank > 21 have d in finitely many square classes t·v². The extra line, "all but finitely many square classes have rank ≤ 21," follows trivially because ℚ*/ℚ*² is infinite. It adds no real content.
- **Not from the wild part.** `Result` is just the hypothesis applied to one quadratic-twist family. The hypothesis says finitely many ℚ-isomorphism classes have rank > 21. The only extra step is the basic fact that twists in different square classes are not ℚ-isomorphic, which is standard (Silverman X.5). This step is the only unconditional input and is textbook. The hypothesis is used as a black box and pulled back to a subfamily, so the dependence is real but trivial. The rule says to answer NO for a special case, and this is one.
- **Novelty.** PPVW themselves discuss quadratic-twist families. Their rank model matches the Goldfeld and Katz–Sarnak conjectures for twist families. Rubin and Silverberg gave an earlier heuristic for bounded ranks in quadratic twist families. Elkies' remark, quoted by PPVW, is that the model would need refining before it predicts anything about high ranks within such families. "Finitely many isomorphism classes ⇒ finitely many twist classes" is an obvious corollary that nobody would publish as new. The exact sentence doesn't appear in the sources I found, but everything in it is already known.
- **Verdict:** Not worth keeping. It's a trivially restricted version of the hypothesis with no new mathematical content.

Sources:
- [PPVW, arXiv 1602.01431](https://arxiv.org/abs/1602.01431)
- [ar5iv version](https://ar5iv.arxiv.org/html/1602.01431)
- [Poonen ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Heuristics for the arithmetic of elliptic curves, arXiv 1711.10112](https://arxiv.org/pdf/1711.10112)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
- [arXiv 2505.16910](https://www.arxiv.org/pdf/2505.16910)
