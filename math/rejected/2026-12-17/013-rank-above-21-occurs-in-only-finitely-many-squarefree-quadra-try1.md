# Rank above 21 occurs in only finitely many squarefree quadratic twists

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [013-rank-above-21-occurs-in-only-finitely-many-squarefree-quadra-try1.lean](013-rank-above-21-occurs-in-only-finitely-many-squarefree-quadra-try1.lean)

## Result
Let E : y² = x³ + ax + b be an elliptic curve over ℚ, so 4a³ + 27b² ≠ 0. For a squarefree integer d, the quadratic twist of E by d is E_d : y² = x³ + ad²x + bd³. Only finitely many squarefree d give a twist E_d with Mordell–Weil rank greater than 21.

## How it follows from the hypothesis
1. **Every twist is elliptic.** For d ≠ 0 the discriminant of E_d is −16·d⁶·(4a³ + 27b²), which is a unit. A squarefree d is never 0, so every E_d is elliptic and the hypothesis applies to it.
2. **Invariants of the twist.** c₄(E_d) = −48·a·d² and c₆(E_d) = −864·b·d³.
3. **What an isomorphism forces.** Suppose E_d = C•F and E_{d'} = C'•F for the same curve F, where C and C' have scaling units u and u'. A change of variables multiplies c₄ by u⁴ and c₆ by u⁶. Eliminating c₄(F) and c₆(F) gives:
   - If a ≠ 0, then (d·u'²)² = (d'·u²)², so d·u'² = ±d'·u².
   - If a = 0, then b ≠ 0 and (d·u'²)³ = (d'·u²)³. Cubing is injective on ℚ, so d·u'² = d'·u².
4. **Squarefree descent.** Suppose d and e are squarefree integers and d·x² = e·y² for rationals x ≠ 0 and y.
   - Clearing denominators gives d·A² = e·B² over ℤ with A ≠ 0.
   - Dividing out gcd(A, B) gives d·a² = e·b² with a and b coprime.
   - Then a² divides e and b² divides d. Since d and e are squarefree, a = ±1 and b = ±1, so d = e.
   Applied to step 3, this gives d = d' or d = −d'.
5. **Finiteness.** For each F in the hypothesis's finite set S, at most two squarefree d satisfy E_d ≅ F: some d₀ and −d₀. The hypothesis puts every squarefree d with rank(E_d) > 21 into one of these sets. A finite union of sets with at most two elements each is finite.

## Why the hypothesis is needed
Mathlib has no results about Mordell–Weil ranks. Without the hypothesis, it is an open problem whether infinitely many quadratic twists of one curve can have rank above 21. Once the hypothesis is assumed, the rest of the argument needs nothing further:
- twists by different squarefree d are almost never isomorphic; only the pair d and −d can be;
- so at most two twists fall into any one isomorphism class;
- so the hypothesis's finite list of exceptional classes contains only finitely many twists.

```lean
/-- The quadratic twist by `d` of the short Weierstrass curve `y² = x³ + a x + b`. -/
def twist (a b : ℚ) (d : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a * (d : ℚ) ^ 2
  a₆ := b * (d : ℚ) ^ 3

/-- In every quadratic twist family of an elliptic curve over `ℚ`, only finitely many
squarefree twists have Mordell–Weil rank greater than 21. -/
def Result : Prop :=
  ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    Set.Finite {d : ℤ | Squarefree d ∧ (21 : Cardinal) < mwRank (twist a b d)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result. Both take E: y² = x³ + ax + b over ℚ with 4a³ + 27b² ≠ 0, twist it by a squarefree integer d to get y² = x³ + ad²x + bd³, and say only finitely many such d give rank > 21. The English adds nothing beyond that.
- **Rests on the wild part only as a special case.** Result is the hypothesis applied to one subfamily: the twists of a single curve. The proof does just two things. It instantiates the hypothesis, then shows only finitely many twists can be isomorphic to each curve on the hypothesis's finite list (only d and −d can share an isomorphism class), using c₄/c₆ invariants and squarefree descent. That second part is routine bookkeeping. So the hypothesis isn't decorative, but Result is just its restriction to twists, which the rubric counts as NO. Result is also much weaker: it gives no uniform bound and says nothing about curves outside one twist family.
- **Known.** "Finitely many squarefree twists of rank > 21" is not proved unconditionally; it is open. But it is an obvious corollary of the PPVW prediction. The idea that ranks are bounded within a quadratic-twist family goes back to the Rubin–Silverberg twist heuristic, which PPVW cite as a predecessor. PPVW also say their model still needs to predict ranks in parametric families like this one. One search found no paper that states this exact twist corollary, but deducing it is trivial. Keeping it would just restate the hypothesis on a smaller family.
- **Verdict.** Not worth keeping.

Sources:
- [PPVW, arXiv 1602.01431](https://arxiv.org/abs/1602.01431) / [ar5iv](https://ar5iv.org/html/1602.01431)
- [Poonen ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [Poonen slides](https://math.mit.edu/~drew/vantage/PoonenSlides.pdf)
- [Heuristics for the arithmetic of elliptic curves, arXiv 1711.10112](https://arxiv.org/pdf/1711.10112)
- [par.nsf.gov 10152049](https://par.nsf.gov/servlets/purl/10152049)
- [Ranks of Jacobians of twists of hyperelliptic curves, arXiv 2612.01623](https://arxiv.org/pdf/2612.01623)
