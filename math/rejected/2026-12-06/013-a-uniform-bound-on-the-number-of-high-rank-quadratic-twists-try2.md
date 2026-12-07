# A uniform bound on the number of high-rank quadratic twists in any twist family

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [013-a-uniform-bound-on-the-number-of-high-rank-quadratic-twists-try2.lean](013-a-uniform-bound-on-the-number-of-high-rank-quadratic-twists-try2.lean)

## Result
There is one absolute constant N with the following property. Take any elliptic curve E : y² = x³ + ax + b over ℚ, so 4a³ + 27b² ≠ 0. Then at most N squarefree integers d give a quadratic twist E_d : y² = x³ + ad²x + bd³ whose Mordell–Weil rank is greater than 21. The same N works for every family of twists.

## How it follows from the hypothesis
1. The hypothesis gives a finite set S of curves. Every elliptic curve of rank greater than 21 is ℚ-isomorphic to some member of S. Set N = 2·|S|.
2. Fix a, b and a finite set T of squarefree d whose twists have rank greater than 21. Each such twist is elliptic because Δ(E_d) = -16 d⁶ (4a³ + 27b²) ≠ 0. So for each d we can pick f(d) ∈ S and a change of variables C_d with E_d = C_d • f(d).
3. Suppose f(x) = f(y). Then E_x = (C_x C_y⁻¹) • E_y, so two short Weierstrass curves are related by a change of variables. Compare the coefficients a₁, a₂, a₃: this forces s = 0, then r = 0, then t = 0. Comparing a₄ and a₆ then gives a nonzero rational w with a x² = w⁴ a y² and b x³ = w⁶ b y³.
4. If b ≠ 0, then x³ = (w²y)³, so x = w²y because cubing is injective on ℚ. If b = 0, then a ≠ 0 and x² = (w²y)², so x = ±w²y.
5. Now x and y are squarefree integers with x = ±(m/n)² y in lowest terms. Since n² is coprime to m², n² divides y, so n = 1. Then m² divides x, so m² = 1. Hence x = ±y.
6. So every fiber of f : T → S has at most two elements, the set {d₀, -d₀}. Therefore |T| ≤ 2·|f(T)| ≤ 2·|S| = N.

## Why the hypothesis is needed
Whether ranks are bounded in even one family of quadratic twists is open, and so is whether one family can contain infinitely many twists of rank above 21. The result claims much more: a single bound on the number of high-rank twists that holds for all families at once. No unconditional method controls ranks of infinitely many twists in this way. In the proof, the only source of the constant is the finite set S from the hypothesis. Everything else (the classification of isomorphisms between short Weierstrass models and the squarefree argument) only shows that each fiber over S has size at most 2.

```lean
/-- The quadratic twist of `y² = x³ + a x + b` by `d`, namely `y² = x³ + a d² x + b d³`. -/
def shortTwist (a b d : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, a * d ^ 2, b * d ^ 3⟩

/-- There is a uniform constant `N` such that in every quadratic twist family of an elliptic
curve `y² = x³ + a x + b` over `ℚ`, at most `N` squarefree twists have rank greater than 21. -/
def Result : Prop :=
  ∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∀ T : Finset ℤ, (∀ d ∈ T, Squarefree d ∧ (21 : Cardinal) < mwRank (shortTwist a b d)) →
      T.card ≤ N
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **MATCH:** The English matches the Lean statement exactly. Both say there is one constant N such that, for every non-singular short Weierstrass curve (4a³+27b² ≠ 0), every finite set of squarefree integers d whose twists y² = x³ + ad²x + bd³ have rank > 21 has size at most N. Using squarefree d rules out d = 0, so every twist is a genuine elliptic curve. The English does not overclaim.
- **FROM_WILD:** NO. The Result does depend on the open part of the hypothesis: nobody can currently prove even that one twist family has only finitely many twists of rank > 21, let alone a bound that works for all families at once. But it is only a direct weakening of the hypothesis. The hypothesis says the curves of rank > 21 fall into finitely many isomorphism classes. The Result just counts how many of those classes a single twist family can hit. The only extra input is a standard fact: two squarefree twists d and d′ of the same curve are isomorphic over ℚ only if d′ = ±d, which gives the factor 2. That takes a few lines. So the Result is a lightly dressed-up special case of the hypothesis. It does not tell us anything new about ranks.
  - The "uniform across all families" part sounds stronger than it is. It comes straight from the hypothesis bounding the total number of exceptional curves over all of ℚ.
  - The heuristic's authors (Park, Poonen, Voight, Wood) say themselves that applying their model to parametric or twist families needs refining, crediting the point to Elkies. This corollary sidesteps that issue by taking the global statement as given.
  - Verdict: not worth keeping. It is a corollary of the hypothesis, not a new consequence.
- **NOVELTY:** I ran one web search. I found no paper that states this uniform twist-count bound explicitly. That is most likely because it is an obvious consequence of the "finitely many curves of rank > 21" prediction in the source paper (arXiv:1602.01431), not because it is new.
  - Sources: [arXiv 1602.01431 (PDF)](https://arxiv.org/pdf/1602.01431), [ar5iv HTML version](https://ar5iv.arxiv.org/html/1602.01431), [Poonen ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf), [Rank frequencies for quadratic twists](https://arxiv.org/pdf/math/0010056), [Average rank in quadratic twist families](https://arxiv.org/pdf/1506.04980)
