# Only finitely many j-invariants occur among elliptic curves of rank greater than 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [013-only-finitely-many-j-invariants-occur-among-elliptic-curves-try1.lean](013-only-finitely-many-j-invariants-occur-among-elliptic-curves-try1.lean)

## Result
Let the j-invariant of a Weierstrass curve over ℚ be j(W) = c₄(W)³ / Δ(W). Then the set of rational numbers that occur as the j-invariant of some elliptic curve over ℚ with Mordell–Weil rank greater than 21 is finite. Put another way: for every rational j outside some finite set, every elliptic curve over ℚ with j-invariant j has rank at most 21. This holds even though each j-invariant has infinitely many non-isomorphic curves over ℚ (its quadratic twists).

## How it follows from the hypothesis
1. **Algebra step.** For any u ≠ 0 in ℚ, (u⁴c)³ / (u¹²d) = c³ / d. Both sides share the factor u¹², which cancels.
2. **The j-invariant does not change under a change of variables.** Under an admissible change of variables C with unit u, c₄ is multiplied by u⁻⁴ and Δ is multiplied by u⁻¹². By step 1, j(C • E) = j(E). This holds for any Weierstrass curve E, including singular ones, where both sides use the same formula.
3. **Using the hypothesis.** Take the finite set S from the Hypothesis. Let W be an elliptic curve of rank greater than 21 with j-invariant j. The Hypothesis gives some E ∈ S and some change of variables C with W = C • E. By step 2, j = j(C • E) = j(E).
4. So the set of such j lies inside the image of the finite set S under the map j. That image is finite, so the set is finite.

## Why the hypothesis is needed
Without the hypothesis, nobody knows how to rule out curves of rank above 21 spread across infinitely many j-invariants. Ruling that out would already be strong progress on the open question of whether ranks are bounded. The hypothesis supplies exactly the missing input: high-rank curves fall into finitely many isomorphism classes, and an invariance argument turns that into finitely many j-invariants. The converse does not hold, because one j-invariant has infinitely many twists. So the Result is strictly weaker than the Hypothesis and is not a rephrasing of it.

```lean
/-- The j-invariant `c₄³ / Δ` of a Weierstrass curve over `ℚ`. -/
def jInv (W : WeierstrassCurve ℚ) : ℚ := W.c₄ ^ 3 / W.Δ

/-- Only finitely many rational numbers occur as j-invariants of elliptic curves over `ℚ`
of Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  Set.Finite {j : ℚ | ∃ W : WeierstrassCurve ℚ,
    W.IsElliptic ∧ (21 : Cardinal) < mwRank W ∧ jInv W = j}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says exactly what the Lean `Result` says: the set of j-invariants c₄³/Δ of elliptic curves over ℚ with rank above 21 is finite. The "put another way" sentence is an equivalent restatement. The remark about quadratic twists is commentary and adds no extra claim.
- **From the wild part: no.** The Result is a direct special case of the Hypothesis. If high-rank curves fall into finitely many ℚ-isomorphism classes, then their j-invariants are finite, because j does not change under a change of variables. That invariance is a basic textbook fact, and the step of taking the image of a finite set under a function is trivial. The hypothesis is used whole, but only through a forgetful map. The write-up itself calls the Result "strictly weaker" than the Hypothesis. No new mathematics comes in between: it is the hypothesis with information thrown away. That is exactly the "restatement or special case" exclusion.
- **Novelty.** Park–Poonen–Voight–Wood's heuristic predicts that only finitely many curves have rank above 21. Finitely many j-invariants follows immediately, so this is an obvious corollary of a known prediction, not something new. I found no separate paper stating the j-invariant version, which is expected for a one-line consequence. One caution on the background: the write-up's "Why wild" says curves of rank at least 32 are now known. I didn't verify that, and it doesn't affect the verdict.
- **Verdict.** Not worth keeping. It is a trivially weakened restatement of the hypothesis.

Searches: "finitely many j-invariants elliptic curves rank greater than 21 Park Poonen Voight Wood heuristic quadratic twists".

Sources:
- [arXiv 1602.01431](https://arxiv.org/abs/1602.01431v3)
- [arXiv PDF](https://arxiv.org/pdf/1602.01431)
- [JEMS article](https://ems.press/journals/jems/articles/16228?na)
- [MIT DSpace](https://dspace.mit.edu/handle/1721.1/124997)
- [Quanta Magazine](https://www.quantamagazine.org/without-a-proof-mathematicians-wonder-how-much-evidence-is-enough-20181031/)
