# Mordell curves y² = x³ + k of rank above 21 come from only finitely many sixth-power-free k

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [013-mordell-curves-y-x-k-of-rank-above-21-come-from-only-finitel-try1.lean](013-mordell-curves-y-x-k-of-rank-above-21-come-from-only-finitel-try1.lean)

## Result
For a nonzero integer k, let E_k be the Mordell curve y² = x³ + k. Call k sixth-power-free if every integer m with m⁶ ∣ k is ±1. Then only finitely many nonzero sixth-power-free integers k give a curve E_k whose Mordell–Weil rank over ℚ is greater than 21.

## How it follows from the hypothesis
1. For k ≠ 0, E_k is an elliptic curve, because its discriminant is −432k² ≠ 0 (`mordell_isElliptic`).
2. Suppose E_k = C • E_{k'} for some admissible change of variables C = (u, r, s, t). Comparing a₁, a₃ and a₂ forces s = 0, then t = 0, then r = 0. Comparing a₆ then gives k = (u⁻¹)⁶·k'. So two isomorphic Mordell curves have parameters that differ by a sixth power of a rational number (`mordell_eq_smul`).
3. Let k and k' be sixth-power-free integers with k = q⁶k' for some q ∈ ℚ. Write q = n/d in lowest terms, so k·d⁶ = n⁶·k'. Since n and d are coprime, d⁶ ∣ k' and n⁶ ∣ k. Sixth-power-freeness makes n and d units, so n⁶ = d⁶ = 1 and k = k' (`sixthPowerFree_eq`).
4. Take the finite set S given by the hypothesis. Every k in the set we want to bound has E_k = C • E for some E ∈ S. So that set lies inside the union over E ∈ S of the sets {k sixth-power-free : E_k ≅ E}.
5. Each of these sets has at most one element. If E_k = C • E and E_{k'} = C' • E, then E_k = (C·C'⁻¹) • E_{k'}, and steps 2 and 3 give k = k'. A finite union of sets with at most one element is finite.

## Why the hypothesis is needed
The sixth-power-free integers k give pairwise non-isomorphic curves E_k. So Result amounts to saying that the ranks in the Mordell family y² = x³ + k are bounded by 21 apart from finitely many twists. Whether ranks in this family are bounded at all is open; no unconditional argument is known. The hypothesis supplies the finiteness, and the steps above move it onto the explicit family. The only nontrivial inputs are the computation with the change-of-variables formulas and the arithmetic of sixth powers.

```lean
/-- The Mordell curve `y² = x³ + k`. -/
def mordell (k : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := k }

/-- `k` is sixth-power-free: the only integers whose sixth power divides `k` are units. -/
def SixthPowerFree (k : ℤ) : Prop := ∀ m : ℤ, m ^ 6 ∣ k → IsUnit m

/-- Only finitely many nonzero sixth-power-free integers `k` give a Mordell curve
`y² = x³ + k` of rank greater than 21. -/
def Result : Prop :=
  {k : ℤ | k ≠ 0 ∧ SixthPowerFree k ∧ (21 : Cardinal) < mwRank (mordell (k : ℚ))}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English claim says what the Lean `Result` says. The set is nonzero integers k that are sixth-power-free (every m with m⁶ ∣ k is a unit), whose curve y² = x³ + k has `mwRank` greater than 21, and the claim is that this set is finite. "Rank" means the same `Module.rank ℤ` of the point group that the hypothesis uses. The English adds nothing.
- **FROM_WILD.** This is a restriction of the hypothesis to one family, which is a special case. The hypothesis says only finitely many isomorphism classes of elliptic curves over ℚ have rank above 21. The Mordell curves y² = x³ + k are a subfamily, and the sixth-power-free k pick one representative per isomorphism class. So the Result is just "the hypothesis, restricted to this subfamily". The derivation needs only two facts. First, isomorphic Mordell curves have parameters that differ by a sixth power. Second, sixth-power-free representatives are unique. Both are standard textbook facts. None of the open part of the hypothesis is used beyond specialising it. The write-up itself says the Result "amounts to" the hypothesis for this family. Per the rules, a special case gets NO. The conclusion is also weaker than the hypothesis, so nothing new comes out of it.
- **NOVELTY.** I ran one search: "Mordell curves y^2=x^3+k rank bounded sextic twists heuristic finitely many Park Poonen Voight Wood twist family". It found no statement of this exact corollary. Related work:
  - [arXiv:2108.10953](https://web3.arxiv.org/abs/2108.10953) (Zhao): heights of points on the sextic-twist Mordell family, not ranks.
  - [arXiv:1910.02284](https://arxiv.org/pdf/1910.02284): a family of Mordell curves with rank at least 6.
  - [arXiv:math/0510001](https://arxiv.org/abs/math/0510001): average rank of quadratic twists of Mordell curves.
  - [NIST record](https://www.nist.gov/node/1845981) (Juyal–Moody–Roy): quadratic twists of y² = x³ − 1.
  - [arXiv:2407.09558](https://arxiv.org/pdf/2407.09558): bounds and Diophantine properties of elliptic curves.
  
  The search didn't surface the Park–Poonen–Voight–Wood paper, so I haven't checked whether it states this corollary. Any expert would see it as immediate.
- **Verdict:** not worth keeping. It is a trivial specialisation of the hypothesis to a subfamily.
