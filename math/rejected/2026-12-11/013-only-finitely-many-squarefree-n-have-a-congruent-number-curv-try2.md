# Only finitely many squarefree n have a congruent number curve y² = x³ − n²x of rank greater than 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [013-only-finitely-many-squarefree-n-have-a-congruent-number-curv-try2.lean](013-only-finitely-many-squarefree-n-have-a-congruent-number-curv-try2.lean)

## Result
Let E_n be the congruent number curve y² = x³ − n²x over ℚ. A squarefree positive integer n is a congruent number (the area of a right triangle with rational sides) exactly when E_n has positive rank. The result says that only finitely many squarefree n ≥ 1 have rank(E_n(ℚ)) > 21. So within the congruent number family, rank above 21 happens only finitely often. This is not known unconditionally. Nothing known controls how ranks are spread across this family.

## How it follows from the hypothesis
1. For n ≠ 0, E_n is elliptic. Its discriminant is Δ = 64n⁶ ≠ 0 (`cc_Δ`, `cc_elliptic`).
2. Take the finite set S from the hypothesis. Every squarefree n with rank > 21 has E_n = C • E for some E ∈ S and some change of variables C. So the set in question lies inside the finite union, over E ∈ S, of the sets {n squarefree : E_n is ℚ-isomorphic to E}.
3. Each of these sets has at most one element. If E_x = C • E and E_y = C' • E, then E = C⁻¹ • E_x, which gives E_y = (C'C⁻¹) • E_x by the group action.
4. Rigidity (`key`). Suppose E_m = D • E_n with D = (u, r, s, t). Comparing a₁, then a₂, then a₃ forces s = 0, r = 0 and t = 0 in turn. Comparing a₄ then gives m² = (n u⁻²)². Both sides are nonnegative, so m = n·w² with w = u⁻¹ ∈ ℚ (`sq_root_eq`).
5. Arithmetic (`nat_eq_of_sq`). Write w = a/b in lowest terms, so m b² = n a² in ℕ. Since a and b are coprime, a² divides m and b² divides n. Both m and n are squarefree, so a = b = 1 and m = n.
6. So the set is contained in a finite union of sets with at most one element each, and it is finite.

## Why the hypothesis is needed
Mathlib does not compute the rank of any curve. Unconditionally, nobody knows whether the congruent number curves have bounded rank, or whether rank above 21 happens infinitely often among them. All the rank information comes from the hypothesis. The real work in the proof is turning "finitely many isomorphism classes" into "finitely many n". That takes the rigidity computation in steps 4 and 5: different squarefree n give curves that are not isomorphic over ℚ, even though they all have j-invariant 1728. So passing to j-invariants tells you nothing about this family.

```lean
/-- The congruent number curve `y^2 = x^3 - n^2 x` over `ℚ`. -/
def congruentCurve (n : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩

/-- Only finitely many squarefree `n` have a congruent number curve of rank above 21. -/
def Result : Prop :=
  Set.Finite {n : ℕ | Squarefree n ∧ (21 : Cardinal) < mwRank (congruentCurve n)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On MATCH.** The English statement matches Result exactly. It says "finitely many squarefree n ≥ 1 with rank(E_n(ℚ)) > 21". Lean's `Squarefree 0` is false, so n = 0, where the curve is singular, is excluded automatically. The rank is the ℤ-rank of the point group, taken as a cardinal. That is the Mordell–Weil rank, with torsion doing no harm. The text also says this is "not known unconditionally", which is true.

**On FROM_WILD.** Result is just the hypothesis restricted to one subfamily: the quadratic twists of y² = x³ − x by squarefree n. The hypothesis says finitely many ℚ-isomorphism classes have rank > 21. The only thing the proof adds is that different squarefree n give curves that are not isomorphic over ℚ. That fact is standard: twists of a curve with j = 1728 are classified by ℚ*/ℚ*⁴, and squarefree n give distinct classes even modulo squares. All the rank content comes from the hypothesis unchanged. Any infinite family of pairwise non-isomorphic curves would give the same corollary. The "rigidity" step is routine bookkeeping. This is a textbook case of the "special case" exclusion.

**On NOVELTY.** Park, Poonen, Voight and Wood predict rank ≤ 21 for all but finitely many curves over ℚ. Applying that prediction to any family of pairwise non-isomorphic curves is immediate, so this corollary is implicit in their paper and in the surveys that discuss it. Separate heuristics specific to quadratic-twist families also exist: Rubin–Silverberg, and Granville / Watkins for twists. My search found no paper that states this exact congruent-number corollary. That is because it is trivial, not because it is new.

**Verdict: not worth keeping.** It is a relabelled instance of the hypothesis.

Sources:
- [Park, Poonen, Voight and Wood, arXiv:1602.01431](https://arxiv.org/abs/1602.01431)
- [Poonen, ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Poonen, slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
- [Rubin–Silverberg, "Ranks of elliptic curves in families of quadratic twists"](https://arxiv.org/pdf/math/9912249)
- [PPVW paper on ar5iv](https://ar5iv.arxiv.org/html/1602.01431)
