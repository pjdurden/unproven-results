# Only finitely many sixth-power-free d give a Mordell curve y² = x³ + d of rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [013-only-finitely-many-sixth-power-free-d-give-a-mordell-curve-y-try1.lean](013-only-finitely-many-sixth-power-free-d-give-a-mordell-curve-y-try1.lean)

## Result
Say an integer d is sixth-power-free when the only integers n with n⁶ dividing d are n = ±1. Then there are only finitely many sixth-power-free integers d for which the Mordell curve y² = x³ + d over ℚ has Mordell–Weil rank greater than 21.

Every Mordell curve is ℚ-isomorphic to one with a sixth-power-free d, so this says that in the whole Mordell family, all but finitely many isomorphism classes have rank at most 21.

## How it follows from the hypothesis
1. **Curves.** Let `mordell d` be the Weierstrass curve [0,0,0,0,d]. Then c₆ = −864·d and Δ = −432·d².
2. **Sixth-power-free implies elliptic.** If d is sixth-power-free then d ≠ 0, because 2⁶ divides 0 and 2 is not a unit. So Δ ≠ 0 and `mordell d` is elliptic.
3. **Applying the hypothesis.** Take the finite set S from the hypothesis. Every bad d (sixth-power-free, rank > 21) satisfies `mordell d = C • E` for some E ∈ S and some change of variables C. So the bad set lies inside the union, over E ∈ S, of the sets T_E = {d sixth-power-free : ∃ C, mordell d = C • E}.
4. **Comparing c₆.** Under a change of variables, c₆ scales by u⁻⁶. If `mordell d = C • E` and `mordell d' = C' • E`, then −864d = (u_C⁻¹)⁶·c₆(E) and −864d' = (u_{C'}⁻¹)⁶·c₆(E). A linear combination of these two equations gives d·a⁶ = d'·b⁶, where a and b are nonzero rationals.
5. **The arithmetic step.** Suppose d and d' are sixth-power-free and d·a⁶ = d'·b⁶. Put q = a/b = n/m in lowest terms. Then d·n⁶ = d'·m⁶ in ℤ, and n⁶, m⁶ are coprime. So n⁶ divides d' and m⁶ divides d. Hence n and m are units, n⁶ = m⁶ = 1, and d = d'.
6. **Conclusion.** Each T_E has at most one element, so it is finite. A finite union of finite sets is finite, so the bad set is finite.

## Why the hypothesis is needed
The Mordell curves y² = x³ + d with sixth-power-free d are pairwise non-isomorphic, so they form infinitely many classes. Nobody knows whether their ranks are bounded, and nobody knows whether only finitely many of them have rank above 21. Nothing in Mathlib computes Mordell–Weil ranks. All the arithmetic content comes from the hypothesis: it puts every high-rank curve into finitely many isomorphism classes. The c₆ scaling argument then shows that each class contains at most one sixth-power-free Mordell curve.

```lean
/-- The Mordell curve `y^2 = x^3 + d` over `ℚ`. -/
def mordell (d : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, (d : ℚ)⟩

/-- `d` is sixth-power-free: the only integers whose sixth power divides `d` are units. -/
def SixthPowerFree (d : ℤ) : Prop := ∀ n : ℤ, n ^ 6 ∣ d → IsUnit n

/-- Only finitely many sixth-power-free `d` give a Mordell curve of rank greater than 21. -/
def Result : Prop :=
  {d : ℤ | SixthPowerFree d ∧ (21 : Cardinal) < mwRank (mordell d)}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English says what the Lean Result says, and no more: the set of sixth-power-free d with mwRank(y² = x³ + d) > 21 is finite. `Module.rank ℤ` of the point group ignores torsion, so it is the usual Mordell–Weil rank. The English remark that every Mordell curve is ℚ-isomorphic to one with sixth-power-free d is correct, though Result does not state it.

**From the wild part: no.** Result is just the hypothesis applied to the Mordell family y² = x³ + d. The hypothesis says that only finitely many isomorphism classes have rank > 21, and Result says the same thing about one subfamily. The proof only translates "finitely many isomorphism classes" into "finitely many sixth-power-free d". That step is standard: E_d ≅ E_{d'} over ℚ exactly when d/d' is a sixth power, a textbook fact (Silverman, Ch. X), here checked through c₆ scaling. No new mathematics comes out of using the wild hypothesis. Both the conjecture and the conclusion stay open, and the conclusion is strictly weaker. This is a restatement for a special family, which the rules say counts as NO.

**Novelty: known.** I ran one search, "Mordell curves y^2=x^3+k rank bounded heuristic finitely many rank greater than". It found no paper that states this exact Mordell-family corollary. I still rate it KNOWN: Park–Poonen–Voight–Wood's heuristic (arXiv 1602.01431) covers all elliptic curves over ℚ, so this is an immediate corollary of a known conjecture. The family-specific papers I found are about twists and average rank, not this bound.
- https://arxiv.org/abs/1602.01431
- [Park–Poonen–Voight–Wood (NSF PAR copy)](https://par.nsf.gov/servlets/purl/10152049)
- [Note on the rank of quadratic twists of Mordell equations](https://arxiv.org/pdf/math/0510001)
- [Juyal–Moody–Roy (NIST)](https://www.nist.gov/node/1845981)

**Verdict:** not worth keeping. It is a decorative special case of the hypothesis.
