# Under the hypothesis, only finitely many prime quadratic twists of any elliptic curve have rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [013-under-the-hypothesis-only-finitely-many-prime-quadratic-twis-try1.lean](013-under-the-hypothesis-only-finitely-many-prime-quadratic-twis-try1.lean)

## Result
Take any rational numbers a and b with 4a³ + 27b² ≠ 0. Then y² = x³ + ax + b is an elliptic curve, and every elliptic curve over ℚ is isomorphic to one of this form. The result says that only finitely many primes p give a quadratic twist

  E_p : y² = x³ + a p² x + b p³

with Mordell–Weil rank greater than 21. No such statement is known unconditionally for the twist family of any curve.

## How it follows from the hypothesis
1. **Each twist is an elliptic curve.** Δ(E_p) = −16 p⁶ (4a³ + 27b²), which is not zero (`delta_short`, `twist_elliptic`). So the hypothesis applies to every E_p.
2. **Assign each bad prime a curve in S.** Let S be the finite set given by the hypothesis. For each prime p with rank(E_p) > 21, the hypothesis gives some E ∈ S and a change of variables C with E_p = C • E. Call this curve f(p) (`choose f hf`).
3. **Pigeonhole.** Suppose there were infinitely many such primes. Since f maps them into the finite set S, there are distinct primes p ≠ q with f(p) = f(q) = E. So E_p = C • E and E_q = D • E (`Set.Infinite.exists_ne_map_eq_of_mapsTo`).
4. **Compare invariants.** A change of variables multiplies c₄ by u⁻⁴ and c₆ by u⁻⁶. For the short form, c₄ = −48a and c₆ = −864b (`c4_short`, `c6_short`). Let c and d be the u⁻¹ of C and D. Then −48 a p² = c⁴ c₄(E) and −48 a q² = d⁴ c₄(E). The same holds for c₆, with exponents 3 and 6.
5. **Cancel.** If a ≠ 0, cancelling gives p² = w⁴ q² with w = c/d ≠ 0 (`no_iso_c4`). If a = 0, then b ≠ 0, and the c₆ relation gives p³ = w⁶ q³ (`no_iso_c6`).
6. **p-adic parity.** Take the p-adic valuation of p^m = w^{2m} q^m (`vpow`, `key`). The left side has valuation m. The right side has valuation 2m·v_p(w), because v_p(q) = 0. So m(1 − 2v_p(w)) = 0. This is impossible for m ≠ 0, because 1 − 2v_p(w) is odd. So the set of bad primes is finite.

## Why the hypothesis is needed
To prove the result you have to control the ranks of infinitely many specific twists E_p. No unconditional theorem bounds ranks by 21 across a twist family outside a finite set. Mathlib does not even prove that the group of rational points is finitely generated. The rest of the argument is algebra: twists by distinct primes are pairwise non-isomorphic, so no two of them can share a representative in S. The hypothesis is the only source of a rank bound. It forces all bad twists into finitely many isomorphism classes, and the algebra shows that only finitely many twists fit into those classes.

```lean
/-- The short Weierstrass curve `y^2 = x^3 + a x + b` over `ℚ`. -/
def shortCurve (a b : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

/-- For every elliptic curve `y^2 = x^3 + a x + b`, only finitely many primes `p` give a
quadratic twist `y^2 = x^3 + a p^2 x + b p^3` of rank greater than 21. -/
def Result : Prop :=
  ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    {p : ℕ | p.Prime ∧ (21 : Cardinal) < mwRank (shortCurve (a * p ^ 2) (b * p ^ 3))}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. Result quantifies over all (a, b) with 4a³ + 27b² ≠ 0, and every elliptic curve over ℚ has such a short model. The set of primes p where y² = x³ + ap²x + bp³ has ℤ-rank > 21 is finite. "Prime quadratic twists of any elliptic curve" says exactly this and nothing more. The modelling looks sound: `mwRank` is the ℤ-module rank of the point group, and Hypothesis quantifies over curves up to admissible change of variables. One more check: the prose says "no such statement is known unconditionally", which is accurate, since no unconditional all-but-finitely-many bound exists for prime twists.
- **From the wild part: no, because Result is just a special case of Hypothesis.** Hypothesis says only finitely many ℚ-isomorphism classes of elliptic curves have rank > 21. Result restricts this to one infinite family, the prime twists of a fixed curve. All the proof adds is the routine fact that twists by distinct primes are pairwise non-isomorphic, which follows from c₄/c₆ scaling and the valuation-parity step. Any infinite family of pairwise non-isomorphic curves gives the same corollary. The wild content (uniformly bounded rank) is used only by restricting it to a subfamily. Nothing new about twist families comes out, and the argument never uses that these are twists beyond the fact that they are distinct. It is a correct but trivial instantiation, so not worth keeping.
- **Novelty: known.** Bounded rank inside quadratic twist families is an older and weaker conjecture than PPVW's claim. Poonen's ICM survey credits Rubin–Silverberg with an earlier boundedness heuristic for a twist family. Honda conjectured bounded rank in such families. Granville's heuristic predicts the maximum rank among the congruent-number twists (Watkins et al. found rank 7 but not 8). PPVW themselves compare their model with the Goldfeld/Katz–Sarnak predictions for twist families. "PPVW ⇒ only finitely many twists of rank > 21" is the obvious corollary of "finitely many curves of rank > 21", so in substance it is not new. I didn't find it stated verbatim, but it is immediate.
- **Searches:** "heuristic ranks quadratic twist families bounded finitely many twists rank Park Poonen Voight Wood".

Sources:
- [PPVW, arXiv 1602.01431](https://arxiv.org/abs/1602.01431) / [ar5iv](https://ar5iv.arxiv.org/html/1602.01431)
- [Poonen ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
- [Watkins et al., ranks of quadratic twists of the congruent number curve](https://discovery-pp.ucl.ac.uk/id/eprint/10038649/7/Watkins_et_all.pdf)
- [Ranks in families of quadratic twists, math/9912249](https://arxiv.org/pdf/math/9912249)
