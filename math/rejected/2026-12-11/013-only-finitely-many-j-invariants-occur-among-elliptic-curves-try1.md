# Only finitely many j-invariants occur among elliptic curves over Q of rank greater than 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [013-only-finitely-many-j-invariants-occur-among-elliptic-curves-try1.lean](013-only-finitely-many-j-invariants-occur-among-elliptic-curves-try1.lean)

## Result
Only finitely many rational numbers occur as the j-invariant of an elliptic curve over ℚ whose Mordell–Weil rank is greater than 21. The j-invariant of a Weierstrass curve is j = c₄³ / Δ, the usual formula. Put another way, curves of rank above 21 come from only finitely many isomorphism classes over ℚ̄. So no family of curves with varying j-invariant can have infinitely many members of rank above 21. For example, a non-isotrivial family over ℚ(t) cannot.

## How it follows from the hypothesis
1. The quantity c₄³/Δ does not change under any admissible change of variables C = (u, r, s, t). Mathlib shows that c₄ becomes u⁻⁴·c₄ and Δ becomes u⁻¹²·Δ. Cubing the first gives (u⁻¹)¹²·c₄³. The common nonzero factor (u⁻¹)¹² then cancels in the quotient (lemma `jInv_smul`).
2. Assume the hypothesis. It gives a finite set S of Weierstrass curves.
3. Take any elliptic W with rank greater than 21. The hypothesis writes W = C • E for some E in S and some change of variables C. By step 1, jInv W = jInv E, so jInv W lies in the image of S under jInv.
4. So the set of j-invariants of curves of rank greater than 21 lies inside the image of a finite set. That image is finite.

## Why the hypothesis is needed
Nothing in Mathlib, and nothing known unconditionally, rules out infinitely many j-invariants among curves of rank greater than 21. If a non-isotrivial family of such curves over ℚ(t) existed, specialising it would give infinitely many j-invariants. The hypothesis turns the unknown behaviour of ranks into a finite list of curves. Getting from that list to finitely many j-invariants needs the invariance in step 1. The result is strictly weaker than the hypothesis, because a single j-invariant has infinitely many non-isomorphic quadratic twists. It still depends on the hypothesis.

```lean
/-- The j-invariant `c₄ ^ 3 / Δ` of a Weierstrass curve over `ℚ`. -/
def jInv (W : WeierstrassCurve ℚ) : ℚ :=
  W.c₄ ^ 3 / W.Δ

/-- Only finitely many j-invariants occur among elliptic curves over `ℚ` of rank above 21. -/
def Result : Prop :=
  Set.Finite {j : ℚ | ∃ W : WeierstrassCurve ℚ,
    W.IsElliptic ∧ (21 : Cardinal) < mwRank W ∧ jInv W = j}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping.

**Match.** The English says the same thing as `Result`: the set of j-invariants c₄³/Δ of elliptic curves over ℚ with Mordell–Weil rank above 21 is finite. The extra English sentences are just restatements. Finitely many j-invariants is the same as finitely many isomorphism classes over ℚ̄, since we are in characteristic 0. Ruling out non-isotrivial families over ℚ(t) is a direct consequence. Neither claims more than `Result` does. The rank definition and the restriction to `IsElliptic` match the hypothesis exactly.

**From wild: no.** The hypothesis does carry all the weight. Unconditionally we only know there are infinitely many j-invariants with rank ≥ 19 (Elkies' families), so `Result` is open. But the proof just pushes the hypothesis's finite set S through the map W ↦ j(W). It uses one fact, that j is unchanged by change of variables, and that is standard Mathlib-level material. So the result is the hypothesis with information thrown away: you get "finitely many ℚ̄-classes" from "finitely many ℚ-classes." That is a trivial weakening, the kind I'm told to reject. The English admits it is "strictly weaker than the hypothesis." Nothing is learned that the hypothesis doesn't already say more strongly.

**Novelty: known.** The Park–Poonen–Voight–Wood paper and Poonen's survey both state the heuristic's prediction that only finitely many curves E over ℚ have rank above 21. Neither source spells out the j-invariant version, but anyone reading it gets it at once from finiteness of curves, and the Lean statement adds nothing new.

Searches: "finitely many j-invariants elliptic curves rank greater than 21 Park Poonen Voight Wood heuristic". Sources:
- [arXiv 1602.01431](https://arxiv.org/abs/1602.01431) (PPVW: "only finitely many E of rank greater than 21"; footnote on Elkies' infinitely many curves of rank ≥ 19)
- [JEMS version](https://ems.press/journals/jems/articles/16228)
- [MIT DSpace](https://dspace.mit.edu/handle/1721.1/124997)
- [Poonen, Heuristics for the arithmetic of elliptic curves, arXiv 1711.10112](https://arxiv.org/abs/1711.10112)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
