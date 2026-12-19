# Every quadratic twist family has only finitely many squarefree twists of rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [013-every-quadratic-twist-family-has-only-finitely-many-squarefr-try2.lean](013-every-quadratic-twist-family-has-only-finitely-many-squarefr-try2.lean)

## Result
Take rationals a, b with 4a³ + 27b² ≠ 0, so that E : y² = x³ + ax + b is an elliptic curve. For an integer d, the quadratic twist of E by d is E_d : y² = x³ + ad²x + bd³.

**Result.** Only finitely many squarefree integers d give a twist E_d with Mordell–Weil rank greater than 21.

For example, take a = -1 and b = 0. Then E_d is the congruent number curve y² = x³ - d²x. So only finitely many squarefree d would have a congruent number curve of rank above 21.

## How it follows from the hypothesis
1. **Each twist is an elliptic curve.** For d ≠ 0, the discriminant of E_d is -16 d⁶ (4a³ + 27b²), which is not zero. A squarefree integer is never 0, so every E_d we consider is elliptic.
2. **Applying the hypothesis.** The hypothesis gives a finite set S of curves. Every twist E_d of rank above 21 equals C • E for some E in S and some admissible change of variables C. So the set of such d lies inside the union, over E in S, of the sets R(E) = {squarefree d : E_d ≅ E}. This union has finitely many pieces.
3. **Which changes of variables link two twists.** Suppose E_d = C • E_e with C = (u, r, s, t). Compare the coefficients a₁, a₂, a₃ to get s = 0, then r = 0, then t = 0. With w = u⁻¹, the coefficients a₄ and a₆ then give a d² = a (e w²)² and b d³ = b (e w²)³. If b ≠ 0, the factorisation 4(x³ - y³) = (x - y)((x - y)² + 3(x + y)²) forces d = e w². If b = 0, then a ≠ 0 and d = ±e w².
4. **Integrality.** Suppose d and e are squarefree integers with d = ±e v², v rational. Write v = p/q in lowest terms. Then d q² = ±e p². Because p and q are coprime, p² divides d and q² divides e. Squarefreeness then makes p and q units, so d = ±e.
5. **Each piece is finite.** Pick any member d₀ of R(E). Then E is a change of variables of E_{d₀}. Since changes of variables form a group acting on curves, every d in R(E) has E_d as a change of variables of E_{d₀}. Steps 3 and 4 then give d = ±d₀. So R(E) has at most two elements, and the union in step 2 is finite.

## Why the hypothesis is needed
Nothing proven says ranks stay bounded inside a quadratic twist family, even for the congruent number family. Mathlib also cannot compute or bound the rank of any of these curves. The finiteness here comes entirely from the hypothesis's finite list of isomorphism classes. The proof's own work is to show that the classes cannot absorb infinitely many twists: steps 3 to 5 prove that one isomorphism class contains at most two squarefree twists of a given family. Without the hypothesis, the twist sets R(E) are still small, but nothing limits how many classes contain a twist of rank above 21.

```lean
/-- The quadratic twist `y² = x³ + a d² x + b d³` of the curve `y² = x³ + a x + b` by `d`. -/
def twist (a b d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a * d ^ 2, a₆ := b * d ^ 3 }

/-- For every elliptic curve `y² = x³ + a x + b` over `ℚ`, only finitely many squarefree
integers `d` give a quadratic twist of rank greater than 21. -/
def Result : Prop :=
  ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    {d : ℤ | Squarefree d ∧ (21 : Cardinal) < mwRank (twist a b d)}.Finite
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches Result. Both say that for any a, b with 4a³ + 27b² ≠ 0, only finitely many squarefree integers d give a twist y² = x³ + ad²x + bd³ of rank above 21. `mwRank` is the ℤ-rank of the full point group, which is the Mordell–Weil rank. Every elliptic curve over ℚ has a short Weierstrass model, so "every quadratic twist family" is fair. The congruent-number example is just the case a = −1, b = 0. The English claims nothing beyond Result.
- **FROM_WILD:** The answer is NO because Result is a direct special case of the hypothesis. The hypothesis says only finitely many isomorphism classes of curves have rank above 21. Result restricts that to the curves inside one twist family. The only step that is not pure logic is that two squarefree twists E_d and E_e are isomorphic only if d = ±e (steps 3–5). That is a standard fact (twists are classified by ℚ*/ℚ*²) and has nothing to do with ranks. The hypothesis is never used for anything except its finite list. Nothing about ranks is proved; finiteness is simply carried over from all curves to one family. Under the brief's rule that a special case counts as NO, this fails. It is true that Result is not known unconditionally, so it does depend on the hypothesis, but only as a weakened copy of it.
- **NOVELTY:** The implication "finitely many curves of rank above 21 ⇒ finitely many twists of rank above 21 in any family" is immediate and folklore. Boundedness of ranks in quadratic twist families has its own literature: Rubin–Silverberg's heuristic for a twist family (cited by PPVW as an earlier boundedness heuristic), and the Goldfeld and Katz–Sarnak conjectures, which PPVW tie their model to. PPVW's heuristic counts all curves over ℚ, so it already contains the twist-family statement. I found no separate statement of this corollary, but it adds nothing new.
- Search: "Park Poonen Voight Wood heuristic quadratic twist family rank bounded all but finitely many twists".
- Sources:
  - [arXiv:1602.01431 (PPVW)](https://arxiv.org/pdf/1602.01431)
  - [ar5iv version](https://ar5iv.arxiv.org/html/1602.01431)
  - [Poonen ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
  - [JEMS version](https://ems.press/journals/jems/articles/16228?na)

**Verdict: not worth keeping.** It is the hypothesis restricted to one twist family, plus a standard fact about when twists are isomorphic.
