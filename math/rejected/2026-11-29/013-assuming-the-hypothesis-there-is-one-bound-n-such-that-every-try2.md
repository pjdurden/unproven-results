# Assuming the hypothesis, there is one bound N such that every elliptic curve over ℚ has at most N quadratic twists of rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [013-assuming-the-hypothesis-there-is-one-bound-n-such-that-every-try2.lean](013-assuming-the-hypothesis-there-is-one-bound-n-such-that-every-try2.lean)

## Result
There is a single natural number N with the following property. Take any elliptic curve E : y² = x³ + ax + b over ℚ, so 4a³ + 27b² ≠ 0. Then at most N squarefree integers d give a quadratic twist E^d : dy² = x³ + ax + b (in Weierstrass form Y² = X³ + ad²X + bd³) whose Mordell–Weil rank is greater than 21. The same N works for every curve E.

## How it follows from the hypothesis
1. **The twists are elliptic.** The twist has discriminant Δ(E^d) = −16(4a³ + 27b²)d⁶. This is nonzero when d ≠ 0, and a squarefree d is never 0.
2. **Matching coefficients.** Suppose E^{d'} = C • E^d for some admissible change of variables C = (u, r, s, t). Compare coefficients a₁, a₂, a₃ in that order. This forces s = 0, then r = 0, then t = 0. Comparing a₄ and a₆ then gives a·d'² = v⁴·a·d² and b·d'³ = v⁶·b·d³, where v = u⁻¹.
3. **Rational squares.** If a ≠ 0, cancel a. If a = 0, then b ≠ 0: cancel b², take sixth powers, and take a cube root of nonnegative numbers. Both cases give d'² = (v²d)², so d' = ±v²d with v ∈ ℚ.
4. **Squarefree rigidity.** Suppose d = q²e with d and e squarefree integers and q ∈ ℚ. Write q = n/m in lowest terms, so dm² = n²e. Coprimality gives m² | e, so m is a unit. Then n² | d, so n is a unit, and d = e. So two squarefree twists of E are ℚ-isomorphic only if d' = ±d.
5. **Counting.** The hypothesis gives a finite set S. Send each exceptional d to a curve f(d) ∈ S that is isomorphic to E^d. If f(d) = f(d₀), then E^d = (C₁C₀⁻¹) • E^{d₀}. By step 4, d = ±d₀, so each fiber of f has at most 2 elements. Therefore #(exceptional d) ≤ 2·#S. Set N = 2·#S. It does not depend on E.

## Why the hypothesis is needed
The Result has a direct consequence on its own: for each fixed elliptic curve over ℚ, only finitely many quadratic twists have rank above 21. Whether ranks in a quadratic twist family are bounded is an open problem, even for one curve such as the congruent number family y² = x³ − n²x with n allowed to have many prime factors. The Result goes further and asks for a bound on the number of exceptional twists that is the same for all curves. Nothing in classical descent theory gives a bound of that kind. The hypothesis provides the finite list S, and the rigidity argument of steps 2 to 4 turns its size into a uniform count of twists.

```lean
/-- The quadratic twist of `y² = x³ + a x + b` by `d`, i.e. `d y² = x³ + a x + b`,
in Weierstrass form `Y² = X³ + a d² X + b d³`. -/
def twist (a b d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a * d ^ 2, a₆ := b * d ^ 3 }

/-- There is a uniform bound `N` such that every elliptic curve `y² = x³ + a x + b` over `ℚ`
has at most `N` quadratic twists by squarefree integers with Mordell–Weil rank above 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∀ T : Finset ℤ, (∀ d ∈ T, Squarefree d ∧ (21 : Cardinal) < mwRank (twist a b (d : ℚ))) →
      T.card ≤ N
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English claim says exactly what `Result` says: one natural number N such that, for every y² = x³ + ax + b with 4a³ + 27b² ≠ 0, every finite set of squarefree d whose twist has `mwRank` > 21 has at most N elements. It claims nothing more. The twist model Y² = X³ + ad²X + bd³ is correct for dy² = x³ + ax + b.
- **FROM_WILD:** It is not provable from known mathematics. Even "finitely many twists of rank > 21 for one fixed curve" is open. But the Result is only a special case of the hypothesis. The hypothesis says finitely many ℚ-isomorphism classes of curves have rank > 21. Quadratic twists by squarefree d are elliptic curves, so they fall under it directly. The only extra work is routine bookkeeping: E^d ≅ E^{d'} forces d' = ±d, which turns #S into N = 2·#S. That step uses the finite list and nothing else from the wild hypothesis, and it adds no new idea. A twist family is a parametric subfamily, and the hypothesis is just applied to it. Even the uniformity is a direct readout, because the finite set S does not depend on E. This is a corollary by restriction, so the answer is NO.
- **Lean modelling check:** `mwRank` is `Module.rank ℤ` of the affine point group with a Cardinal comparison, which is fine. The hypothesis quantifies "up to variable change" over a Finset, which is a faithful encoding. I found no vacuity: the hypothesis is not trivially true or false as stated.
- **Context:** The Park–Poonen–Voight–Wood heuristic predicts finitely many curves of rank > 21. Their paper repeats Elkies' point that the heuristic is not convincing until it is refined for parametric families such as twist families. Rubin–Silverberg give a separate heuristic for bounded ranks in quadratic twist families. Both already imply qualitatively that twists of rank > 21 are bounded. I found no source that states this exact formulation: a uniform bound N on the number of exceptional twists, across all curves. It is an obvious corollary, though, not a new insight.
- **Searches:** I ran one search: "quadratic twists rank bounded heuristic Park Poonen Voight Wood finitely many twists rank greater than".

**Verdict:** Not worth keeping. It is correct and correctly stated, but it only restricts the hypothesis to twist families.

Sources:
- [arXiv 1602.01431 (PPVW)](https://arxiv.org/abs/1602.01431)
- [ar5iv PPVW](https://ar5iv.arxiv.org/html/1602.01431)
- [Poonen ICM 2018](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
- [Heuristics for the arithmetic of elliptic curves, arXiv 1711.10112](https://arxiv.org/pdf/1711.10112)
- [Rubin–Silverberg twist ranks, Exp. Math.](https://projecteuclid.org/download/pdf_1/euclid.em/1045759523)
