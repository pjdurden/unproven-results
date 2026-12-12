# One constant bounds, for every elliptic curve, how many prime quadratic twists have rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [013-one-constant-bounds-for-every-elliptic-curve-how-many-prime-try2.lean](013-one-constant-bounds-for-every-elliptic-curve-how-many-prime-try2.lean)

## Result
There is one natural number N with the following property. Take any elliptic curve E : y² = x³ + Ax + B over ℚ, so A, B are rational and 4A³ + 27B² ≠ 0. For a prime p, its quadratic twist is E^(p) : y² = x³ + p²A x + p³B. Then at most N primes p give a twist E^(p) of Mordell–Weil rank greater than 21.

The same N works for every curve. Without assuming something, it is not known even for one fixed curve that only finitely many of its prime twists have rank above 21. A bound that is the same for all curves is a stronger statement.

## How it follows from the hypothesis
1. The hypothesis gives a finite set S of Weierstrass curves. Every elliptic curve of rank greater than 21 is ℚ-isomorphic to some member of S. Set N = |S|.
2. Fix A, B with 4A³ + 27B² ≠ 0 and a prime p. The twist E^(p) has discriminant -16 p⁶ (4A³ + 27B²), which is not zero, so E^(p) is elliptic (`twist_elliptic`).
3. Let T be any finite set of primes whose twists have rank greater than 21. By step 1, each p in T gets a curve f(p) in S and a change of variables C_p with E^(p) = C_p • f(p).
4. Suppose f(p) = f(q). Then E^(p) = (C_p C_q⁻¹) • E^(q). So it is enough to show that if E^(p) ≅ E^(q) over ℚ, then p = q (`twist_inj`):
   - A change of variables with scaling u multiplies c₄ by u⁻⁴ and c₆ by u⁻⁶. For y² = x³ + αx + β we have c₄ = -48α and c₆ = -864β. Put v = u⁻¹. This gives p²A = v⁴q²A and p³B = v⁶q³B.
   - If B ≠ 0, then p³ = (v²q)³. If B = 0, then A ≠ 0 and p² = (v²q)². Both p and v²q are positive, so in either case p = v²q.
   - Take the p-adic valuation of both sides. If p ≠ q, the left side has valuation 1 and the right side has valuation 2·v_p(v), which is even. That is a contradiction, so p = q.
5. So f is injective from T into S, and |T| ≤ |S| = N.

## Why the hypothesis is needed
Without the hypothesis, the ranks of quadratic twists are not under control. It is not known that any fixed elliptic curve has only finitely many prime twists of rank above 21. Having one constant that works for all curves at once is a stronger claim still.

The hypothesis turns infinitely many twist families into one finite pigeonhole. Step 4 shows that an isomorphism class contains at most one prime twist of a given curve. Only |S| classes have rank above 21, so every curve gets the same bound.

```lean
/-- The short Weierstrass curve `y^2 = x^3 + A x + B` over `ℚ`. -/
def shortW (A B : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

/-- There is a single constant `N` such that every elliptic curve `y^2 = x^3 + A x + B`
over `ℚ` has at most `N` prime quadratic twists `y^2 = x^3 + p^2 A x + p^3 B`
of Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ A B : ℚ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧
        (21 : Cardinal) < mwRank (shortW ((p : ℚ) ^ 2 * A) ((p : ℚ) ^ 3 * B))) →
      T.card ≤ N
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says that every finite set of primes p whose twists y² = x³ + p²Ax + p³B have rank > 21 has at most N elements, with one N for all (A, B) where 4A³ + 27B² ≠ 0. That is the same as saying at most N such primes exist for each curve. The English says exactly this. The remarks about what is unknown without the hypothesis are commentary, not extra claims.
- **From wild: no.**
  - The hypothesis is a finite list S of ℚ-isomorphism classes containing every curve of rank > 21. The Result just applies it to one family. It notes that two prime twists of the same curve are not ℚ-isomorphic, which is a routine check of c₄ and c₆ plus a p-adic valuation. Then it counts: each class holds at most one twist, so N = |S|.
  - So the Result is a special case of the hypothesis, cut down to the twist families and weakened by counting. The only real content is twist injectivity, and that is standard. Neither the bound nor the proof needs anything beyond that pigeonhole step.
  - A hostile referee would call this a one-line remark that follows from the hypothesis, not a new consequence. It also loses information: the hypothesis says the bad curves are finite overall, while the Result only bounds them in each family. That fits the "special case" rule for answering NO.
- **Novelty: known.**
  - In the PPVW paper (arXiv 1602.01431) and Poonen's ICM 2018 survey, the stated consequence is that ranks are bounded for all but finitely many curves. Applying that to twist families, or to any family of pairwise non-isomorphic curves, is immediate.
  - Bounded rank in quadratic twist families was already studied as a heuristic by Rubin–Silverberg, and PPVW cite it.
  - I didn't find this exact uniform statement for prime twists written down anywhere. It is still a trivial specialization of the known consequence, not a new result.
  - Search run: "quadratic twists rank bounded uniformly finitely many twists rank greater than heuristic Park Poonen Voight Wood consequence".

Sources:
- [PPVW, arXiv 1602.01431](https://arxiv.org/pdf/1602.01431)
- [Poonen ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
- [MIT DSpace: heuristic for boundedness](https://dspace.mit.edu/handle/1721.1/124997)
- [Heuristics for the arithmetic of elliptic curves, arXiv 1711.10112](https://arxiv.org/pdf/1711.10112)
- [Ranks of twists and Hilbert's Tenth Problem, arXiv 0904.3709](https://arxiv.org/pdf/0904.3709)
