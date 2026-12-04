# Under the hypothesis, all but finitely many j-invariants have only curves of rank at most 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [013-under-the-hypothesis-all-but-finitely-many-j-invariants-have-try2.lean](013-under-the-hypothesis-all-but-finitely-many-j-invariants-have-try2.lean)

## Result
Only finitely many rational numbers j are the j-invariant of an elliptic curve over ℚ with Mordell–Weil rank greater than 21. Put the other way: for all but finitely many j ∈ ℚ, every elliptic curve over ℚ with j-invariant j has rank at most 21.

This bounds whole infinite families at once. For j ≠ 0, 1728, the curves over ℚ with j-invariant j are exactly the quadratic twists of one fixed curve, and there are infinitely many non-isomorphic ones. For j = 1728 they are the quartic twists and for j = 0 the sextic twists. So the Result says that for all but finitely many j, the entire twist family with that j-invariant, infinitely many curves, has rank at most 21. In the Lean code the j-invariant is written as c₄³/Δ. For elliptic curves this is the usual j-invariant.

## How it follows from the hypothesis
1. **The j-invariant does not change under change of variables.** A change of variables with scaling unit u multiplies c₄ by u⁻⁴ and Δ by u⁻¹². So c₄³/Δ gets multiplied by u⁻¹²/u⁻¹² = 1 (lemma `jInv_smul`, using Mathlib's `variableChange_c₄` and `variableChange_Δ`).
2. **Take the finite set from the hypothesis.** The hypothesis gives a finite set S of Weierstrass curves. Every elliptic curve of rank greater than 21 has the form C • E for some E in S and some change of variables C.
3. **Map S to its j-invariants.** The image of S under the j-invariant is a finite set of rational numbers.
4. **Every bad j-invariant is in that image.** Suppose j is the j-invariant of an elliptic curve W with rank greater than 21. By step 2, W = C • E with E in S. By step 1, j = j(C • E) = j(E), so j lies in the finite set from step 3. A subset of a finite set is finite, so the Result follows.

## Why the hypothesis is needed
No known unconditional theorem rules out infinitely many j-invariants that each carry a curve of rank above 21. For any single j there are only conditional or heuristic results about the ranks of its twists. Nothing known controls ranks across infinitely many twist families at once. Curves of rank above 21 are known to exist, so the set in the Result is not empty. Proving it is finite needs a global finiteness statement about high-rank curves, which is exactly what the hypothesis provides. Steps 1 and 3 are the only extra input, and the hypothesis is used in full, not just on one chosen family.

```lean
/-- The `j`-invariant `c₄³ / Δ` of a Weierstrass curve over `ℚ`
(for an elliptic curve this is the usual `j`-invariant). -/
def jInv (W : WeierstrassCurve ℚ) : ℚ := W.c₄ ^ 3 / W.Δ

/-- Only finitely many rational numbers occur as the `j`-invariant of an elliptic curve
over `ℚ` of Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  Set.Finite {j : ℚ | ∃ W : WeierstrassCurve ℚ,
    W.IsElliptic ∧ jInv W = j ∧ (21 : Cardinal) < mwRank W}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English claim says the same thing as `Result`: only finitely many j ∈ ℚ are the j-invariant of an elliptic curve with Mordell–Weil rank above 21. The background about twists is correct: for j ≠ 0, 1728 the curves with that j are quadratic twists, for j = 1728 quartic twists, and for j = 0 sextic twists. Measuring rank with `Module.rank ℤ` on the point group is fine, because torsion adds nothing to it. One small point: "Nothing known controls ranks across infinitely many twist families" is commentary, not part of the claim.
- **FROM_WILD = NO.** The Result is just a weaker form of the Hypothesis. The Hypothesis says there are finitely many high-rank curves up to ℚ-isomorphism. Isomorphic curves have the same j-invariant, so taking j of that finite set gives a finite set of j's. That is the whole argument: invariance of j under a change of variables plus "the image of a finite set is finite." The wild part of the Hypothesis (finiteness of high-rank curves) carries all the weight, and the Result only throws information away. It says less than the Hypothesis, since it allows infinitely many high-rank twists inside each bad j-family. Nothing about elliptic curves goes into the step from one to the other. This is the "restatement or special case" situation, so it is not worth keeping as a new consequence. The note that "the hypothesis is used in full" is misleading: it is used in full only in the sense that it is weakened as a whole.
- **NOVELTY.** One search: "finitely many j-invariants elliptic curves rank greater than 21 quadratic twists heuristic Park Poonen Voight Wood." It found the PPVW paper (arXiv 1602.01431, published in JEMS 2019) and Poonen's ICM 2018 survey. Both state the finiteness of high-rank curves and discuss boundedness within quadratic twist families (Goldfeld, Katz–Sarnak, Rubin–Silverberg). I found no source stating the finitely-many-j form, but it follows immediately from the paper's main claim. "NOT FOUND" means no explicit statement turned up, not that the idea is new.

Sources:
- [arXiv 1602.01431 (PPVW)](https://arxiv.org/abs/1602.01431v3)
- [MIT DSpace record](https://dspace.mit.edu/handle/1721.1/124997)
- [JEMS article](https://ems.press/journals/jems/articles/16228?na)
- [Poonen ICM 2018](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
