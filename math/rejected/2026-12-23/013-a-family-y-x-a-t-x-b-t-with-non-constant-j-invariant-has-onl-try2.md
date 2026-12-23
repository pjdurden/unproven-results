# A family y² = x³ + A(t)x + B(t) with non-constant j-invariant has only finitely many rational parameters t giving rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [013-a-family-y-x-a-t-x-b-t-with-non-constant-j-invariant-has-onl-try2.lean](013-a-family-y-x-a-t-x-b-t-with-non-constant-j-invariant-has-onl-try2.lean)

## Result
Take polynomials A(t), B(t) ∈ ℚ[t] such that A³ and B² are linearly independent over ℚ. When the family is not identically singular, this is the same as saying the j-invariant j(t) = 6912·A(t)³/(4A(t)³ + 27B(t)²) is not constant. Consider the family E_t : y² = x³ + A(t)x + B(t). Then only finitely many t ∈ ℚ make E_t an elliptic curve with Mordell–Weil rank greater than 21.

The result is about the parameters t themselves, not about isomorphism classes. A consequence: no non-isotrivial one-parameter family can have rank above 21 at infinitely many rational specializations. For example, a rank-22 elliptic surface over ℚ(t) with non-constant j would do exactly that, by Silverman's specialization theorem.

## How it follows from the hypothesis
1. Compute the invariants of the specialized curve: c₄(E_t) = -48·A(t) and c₆(E_t) = -864·B(t) (`fam_c₄`, `fam_c₆`).
2. Under an admissible change of variables with scaling unit u, c₄ is multiplied by u⁻⁴ and c₆ by u⁻⁶. So if E_t = C • E, there is a v with -48A(t) = v⁴c₄(E) and -864B(t) = v⁶c₆(E) (`rel_of_eq`).
3. For each E, define the polynomial P_E = (-48)³c₆(E)²·A³ − 864²c₄(E)³·B² (`relPoly`). Step 2 makes both terms equal to v¹²c₄(E)³c₆(E)², so P_E(t) = 0.
4. The hypothesis gives a finite set S. Every t with E_t elliptic and rank > 21 has some E ∈ S with E_t = C • E.
5. If P_E ≠ 0, then t is one of its finitely many roots. If P_E = 0, linear independence forces c₄(E) = 0, so A(t) = 0 by step 2. Independence also shows A ≠ 0, so t is one of A's finitely many roots.
6. So the set of such t lies inside the finite set roots(A) ∪ ⋃_{E∈S} roots(P_E).

## Why the hypothesis is needed
Without it, nothing stops a non-isotrivial family from having rank ≥ 22 at infinitely many rational parameters. The record ranks for elliptic surfaces over ℚ(t) (Elkies, rank at least 18) do not rule out a rank-22 surface. If one exists, Silverman's specialization theorem would give rank ≥ 22 at all but finitely many t, contradicting the Result. Proving the Result without the hypothesis would mean ruling out every such family and every infinite sparse set of high-rank fibres, which is open. The hypothesis does the essential work: it shrinks infinitely many fibres to finitely many isomorphism classes. The step from finitely many classes to finitely many parameters needs non-constant j, carried out through the c₄/c₆ relation polynomial.

```lean
/-- The specialization at `t` of the family `y² = x³ + A(t) x + B(t)`. -/
def fam (A B : Polynomial ℚ) (t : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A.eval t, a₆ := B.eval t }

/-- In a family with `A³`, `B²` linearly independent (non-constant `j`), only finitely many
rational parameters give an elliptic curve of rank greater than 21. -/
def Result : Prop :=
  ∀ A B : Polynomial ℚ,
    (∀ α β : ℚ, Polynomial.C α * A ^ 3 = Polynomial.C β * B ^ 2 → α = 0 ∧ β = 0) →
    {t : ℚ | (fam A B t).IsElliptic ∧ (21 : Cardinal) < mwRank (fam A B t)}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The English statement says what `Result` says, no more and no less. The condition that A³ and B² are linearly independent over ℚ is the same as j(t) being non-constant. Linear independence also rules out families that are singular at every t, since 4A³+27B² ≡ 0 would make A³ and B² dependent. Both versions count parameters t, not isomorphism classes, and both use rank > 21 with the same `mwRank`. The extra Silverman-specialization remark in the English is offered as a consequence, not stated as part of the result, so it does not overclaim.

**From the wild part: no, it is a special case.** The hypothesis says only finitely many ℚ-isomorphism classes have rank > 21. The Result just looks at that statement inside one non-isotrivial family. Getting from "finitely many classes" to "finitely many t" uses only elementary facts, with no arithmetic input:
- j(t) = j₀ has finitely many solutions when j is non-constant.
- The c₄/c₆ relation polynomial handles twists, plus a side case at the roots of A.

All the depth sits in the hypothesis, and the reduction is a routine weakening of it. Under the rubric ("restatement or special case" means NO), this fails. The hypothesis is used for real, not just decoratively, but it is used to prove a strictly weaker version of itself. The interesting application would be "every non-isotrivial E/ℚ(t) has rank ≤ 21". That follows from the Result plus Silverman's specialization theorem, but the Lean `Result` does not formalize it. It is also the folklore reading of the Park–Poonen–Voight–Wood (PPVW) heuristic: they explicitly discuss parametric high-rank families and Elkies-type constructions as the main issue for their model.

**Novelty.** I didn't find this exact statement in print. The searches were the arXiv abstract page and a web search for PPVW together with ℚ(t), specialization, non-isotrivial families and rank 21. The implication "finitely many high-rank curves ⇒ bounded rank in non-isotrivial families" is standard folklore, and PPVW discuss parametric families directly. So "not found" means no literal citation, not a new idea.

**Verdict:** not worth keeping. It is a correctly formalized but trivial corollary of the hypothesis.

Sources:
- [arXiv:1602.01431 (PPVW)](https://arxiv.org/abs/1602.01431)
- [PPVW PDF](https://arxiv.org/pdf/1602.01431)
- [ar5iv HTML version](https://ar5iv.arxiv.org/html/1602.01431)
- [JEMS published version (NSF PAR)](https://par.nsf.gov/servlets/purl/10152049)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
- [Poonen ICM 2018](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
