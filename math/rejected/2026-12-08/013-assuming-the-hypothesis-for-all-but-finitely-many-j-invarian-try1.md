# Assuming the hypothesis, for all but finitely many j-invariants, every curve with that j-invariant has rank at most 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [013-assuming-the-hypothesis-for-all-but-finitely-many-j-invarian-try1.lean](013-assuming-the-hypothesis-for-all-but-finitely-many-j-invarian-try1.lean)

## Result
Assume the hypothesis. Then for all but finitely many rational numbers j, every elliptic curve over ℚ with j-invariant j has Mordell–Weil rank at most 21.

For a fixed j there are infinitely many curves that are pairwise non-isomorphic over ℚ, namely the quadratic twists. So for all but finitely many j-invariants, the result bounds the ranks of a whole infinite family of curves at once. The hypothesis on its own says nothing directly about j-invariants or twist families.

## How it follows from the hypothesis
1. The hypothesis gives a finite set S of Weierstrass curves. Every elliptic curve W of rank greater than 21 equals C • E for some E in S and some admissible change of variables C.
2. Define a function `jOrZero` on Weierstrass curves. It returns the j-invariant if the curve is elliptic and 0 otherwise. Applying it to S gives the finite set `S.image jOrZero` of rationals.
3. Suppose j is a "bad" value, meaning some elliptic W has j-invariant j and rank not at most 21. Since cardinals are linearly ordered, the rank is greater than 21. By step 1, W = C • E with E in S.
4. E is elliptic: E = C⁻¹ • (C • E), and being elliptic is preserved by changes of variables (`inv_smul_smul` plus the Mathlib instance for `C • W`).
5. A change of variables does not change the j-invariant (`variableChange_j`). So j = (C • E).j = E.j = jOrZero E, which means j lies in `S.image jOrZero`.
6. The set of bad values is therefore contained in a finite set, so it is finite. `Filter.eventually_cofinite` turns this into the cofinite statement.

## Why the hypothesis is needed
Without the hypothesis, the result would require ranks to be at most 21 on every quadratic twist family, except for finitely many j-invariants. That is a uniform statement about infinitely many twists of almost every curve, and it is open. Mathlib cannot prove anything of this kind unconditionally: it has no tools that bound the ranks of elliptic curves. In the proof, the finite set of j-invariants comes entirely from the finite set S that the hypothesis provides.

```lean
/-- For all but finitely many rationals `j`, every elliptic curve over `ℚ` with
j-invariant `j` (including all of its infinitely many twists) has rank at most 21. -/
def Result : Prop :=
  ∀ᶠ j in Filter.cofinite, ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    W.j = j → mwRank W ≤ 21
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim and the Lean `Result` say the same thing: for cofinitely many rationals j, every elliptic W with W.j = j has mwRank W ≤ 21. The English doesn't add anything. Because `Module.rank ℤ` ignores torsion, `mwRank` really is the Mordell–Weil rank. The comment that each j covers infinitely many twists is accurate context, not an extra claim.
- **Why FROM_WILD is NO.** `Result` is a direct weakening of `Hypothesis`, not a new consequence of it. The hypothesis says there are finitely many ℚ-isomorphism classes of curves with rank above 21. The result only says those curves have finitely many j-invariants, which is just "the image of a finite set is finite", plus the fact that a change of variables doesn't change j.
  - The result is actually strictly weaker: one bad j could carry infinitely many bad twists. That is consistent with the result but not with the hypothesis.
  - The proof's main step is `S.image jOrZero`. The hypothesis is used once to get the finite set S, and only finiteness matters.
  - The text says the result bounds whole infinite twist families at once. That is just what "finitely many exceptional curves" already gives when grouped by j. It is restating the hypothesis, not drawing a real consequence from it.
  - It is still open unconditionally, so it does depend on the hypothesis, but only trivially. By the rubric that means NO.
- **Novelty: KNOWN.** This is an immediate observation that anyone reading the PPVW conjecture would make, so it is not a new result. The PPVW paper itself discusses quadratic twist families and parametric families as the setting for its boundedness heuristic, including Elkies's caveat about refining the model for such families. That context makes "bounded ranks per j outside a finite set" standard folklore. I found no separate paper stating it, because it is too trivial to publish.
- Searches: "Park Poonen Voight Wood heuristic rank at most 21 finitely many elliptic curves quadratic twists".
- Verdict: not worth keeping.

Sources:
- [arXiv 1602.01431 (PPVW)](https://arxiv.org/pdf/1602.01431)
- [ar5iv version](https://ar5iv.arxiv.org/html/1602.01431)
- [MIT DSpace record](https://dspace.mit.edu/handle/1721.1/124997)
- [Poonen ICM 2018](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
