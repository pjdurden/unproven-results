# Curves of rank above 21 have only finitely many j-invariants

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [013-curves-of-rank-above-21-have-only-finitely-many-j-invariants-try1.lean](013-curves-of-rank-above-21-have-only-finitely-many-j-invariants-try1.lean)

## Result
Only finitely many rational numbers occur as the j-invariant j = c₄³/Δ of an elliptic curve over ℚ whose Mordell–Weil rank is greater than 21.

## How it follows from the hypothesis
1. Define the j-invariant of a Weierstrass curve over ℚ as jInv W = c₄³/Δ. This makes sense for every Weierstrass curve, elliptic or not.
2. An admissible change of variables C with scaling factor u does not change the j-invariant. Mathlib's transformation rules give c₄(C • E) = u⁻⁴ c₄(E) and Δ(C • E) = u⁻¹² Δ(E). So (u⁻⁴ c₄)³ / (u⁻¹² Δ) = u⁻¹² c₄³ / (u⁻¹² Δ) = c₄³/Δ, because u⁻¹² ≠ 0. This also holds when Δ = 0.
3. Let S be the finite set of curves from the hypothesis. Take any elliptic W of rank > 21. The hypothesis gives some E in S and some C with W = C • E. By step 2, jInv W = jInv E, and jInv E lies in the finite set jInv(S).
4. So every j-invariant of a curve with rank > 21 lies in the finite set jInv(S), and the set of such j-invariants is therefore finite.

## Why the hypothesis is needed
Nothing in Mathlib limits which j-invariants high-rank curves can have. Proving finiteness without the hypothesis would be a new unconditional theorem about how ranks are distributed. The statement is weaker than the hypothesis: quadratic twists share a j-invariant but are not ℚ-isomorphic. So Result would allow infinitely many twists of rank > 21, while the hypothesis would not. All of Result's content is the finiteness that the hypothesis supplies. Step 2 is the only part that holds without it.

```lean
/-- The j-invariant `c₄³ / Δ` of a Weierstrass curve over `ℚ`. -/
def jInv (W : WeierstrassCurve ℚ) : ℚ := W.c₄ ^ 3 / W.Δ

/-- Only finitely many rational numbers are j-invariants of elliptic curves over `ℚ`
of rank greater than 21. -/
def Result : Prop :=
  {j : ℚ | ∃ W : WeierstrassCurve ℚ, W.IsElliptic ∧ (21 : Cardinal) < mwRank W ∧
      jInv W = j}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as `Result`: only finitely many rational numbers are j = c₄³/Δ of an elliptic curve over ℚ with rank > 21. It claims nothing extra. The remark about twists only explains why `Result` is weaker. It doesn't add to the claim.
- **Not from the wild part.** `Result` is a direct, strictly weaker consequence of the hypothesis. The hypothesis says finitely many ℚ-isomorphism classes. The result just applies the j-invariant map, which doesn't change under isomorphism, to that finite set. The only non-trivial step is that j doesn't change under an admissible change of variables, and that is textbook mathematics already available in Mathlib. All the content comes from the hypothesis, and the step from hypothesis to result adds nothing new. This is the "special case / weakening" situation, so FROM_WILD is NO. Nothing is learned about ranks that the hypothesis doesn't already say more strongly.
- **Novelty.** Park–Poonen–Voight–Wood ([arXiv 1602.01431](https://arxiv.org/pdf/1602.01431); [JEMS](https://ems.press/journals/jems/articles/16228?na); [MIT DSpace](https://dspace.mit.edu/handle/1721.1/124997)) predict finitely many curves of rank > 21. Any reader would see finiteness of their j-invariants as an immediate corollary, since j determines a curve up to twist. The paper doesn't spell out the j-invariant version separately, but it is a trivial restatement of a known prediction, not a new statement. See also Poonen's [ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf) and [arXiv 1711.10112](https://arxiv.org/pdf/1711.10112).
- **Verdict:** not worth keeping. It is a decorative corollary that loses information compared with the hypothesis.
