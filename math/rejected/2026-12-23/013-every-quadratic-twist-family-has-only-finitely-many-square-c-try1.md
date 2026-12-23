# Every quadratic twist family has only finitely many square classes of twists with rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [013-every-quadratic-twist-family-has-only-finitely-many-square-c-try1.lean](013-every-quadratic-twist-family-has-only-finitely-many-square-c-try1.lean)

## Result
Take rationals a, b with a ≠ 0, b ≠ 0 and 4a³ + 27b² ≠ 0, so the curve y² = x³ + ax + b is elliptic and its j-invariant is neither 0 nor 1728. For nonzero d, let E_d be its quadratic twist y² = x³ + a d² x + b d³. Then there is a finite set T of rationals with this property: whenever E_d has Mordell–Weil rank greater than 21, d = t·q² for some t ∈ T and some rational q. Since the twists are indexed by the square class of d, this says that in any quadratic twist family only finitely many twists have rank greater than 21.

## How it follows from the hypothesis
1. For d ≠ 0, the discriminant of E_d is −16(4a³+27b²)d⁶, which is nonzero. So every E_d is elliptic (`twist_Δ`, `twist_isElliptic`).
2. The invariants of E_d are c₄ = −48ad² and c₆ = −864bd³ (`twist_c₄`, `twist_c₆`).
3. Rigidity (`twist_sq_class`): suppose E_d = C • E_{d₀} for an admissible change of variables C, and write v = u⁻¹. Then c₄ scales by v⁴ and c₆ by v⁶. Because a ≠ 0 and b ≠ 0, this gives d² = v⁴d₀² and d³ = v⁶d₀³. Hence v⁴d₀²(d − v²d₀) = 0, and since v and d₀ are nonzero, d = d₀·v².
4. The hypothesis gives a finite set S of curves. For each E ∈ S, choose one nonzero d_E whose twist is isomorphic to E, if such a d exists. Let T be the image of S under E ↦ d_E.
5. Suppose E_d has rank greater than 21. By step 1 and the hypothesis, E_d = C • E for some E ∈ S. Since d_E exists, E_{d_E} = C₀ • E, so E_d = (C·C₀⁻¹) • E_{d_E}. Step 3 then gives d = d_E·q².

## Why the hypothesis is needed
Mathlib knows nothing about Mordell–Weil ranks of particular curves. Without some input about ranks, nothing limits how many square classes d could have E_d of rank greater than 21. A uniform finiteness statement for the ranks of twists of a fixed curve is open unconditionally. The wild claim supplies exactly the finiteness used here, and the algebra of steps 1 to 3 carries it into each twist family.

```lean
/-- The quadratic twist `y² = x³ + a d² x + b d³` of `y² = x³ + a x + b` by `d`. -/
def twist (a b d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a * d ^ 2, a₆ := b * d ^ 3 }

def Result : Prop :=
  ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ∃ T : Finset ℚ, ∀ d : ℚ, d ≠ 0 → (21 : Cardinal) < mwRank (twist a b d) →
      ∃ t ∈ T, ∃ q : ℚ, d = t * q ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result accurately. It keeps the side conditions a≠0, b≠0, 4a³+27b²≠0 and the twist y² = x³+ad²x+bd³. It concludes that a finite set T exists such that rank > 21 forces d ∈ T·(ℚ*)². The phrase "only finitely many twists have rank > 21" is the right reading once twists are indexed by square class. That is fair, because for j ≠ 0, 1728 the square class of d determines the twist up to ℚ-isomorphism (step 3). The English claims nothing more than this.
- **FROM_WILD: NO.** Result is just the Hypothesis restricted to one quadratic-twist family. The Hypothesis gives a finite set of isomorphism classes of rank > 21 over all of ℚ. Result keeps only the classes that lie in one family. The rest of the work is routine algebra:
  - every twist E_d is elliptic;
  - c₄ and c₆ scale under a change of variables;
  - so for j ≠ 0, 1728, twists that are isomorphic over ℚ have d values in the same square class.

  That is a textbook fact, and it adds no mathematics. The wild hypothesis is used only as an instantiated special case. Result is open unconditionally, but only because it is a special case of an open statement, which is exactly what the rubric rules out. One more point weakens it: Result covers only a single family, which is far weaker than the Hypothesis. Experts already expect twist families to have bounded rank. That is the Rubin–Silverberg and Granville/Watkins line of heuristics, and it rests on separate grounds, so this corollary adds nothing.
- **NOVELTY: KNOWN.** Applying "finitely many curves of rank > r" to a twist family is immediate, and the literature discusses it directly:
  - Poonen's ICM survey treats twist-family boundedness heuristics, including Rubin–Silverberg on a quadratic-twist family. It also cites Elkies's point that the model would need refining to predict rank distributions in such families.
  - The PPVW paper compares its model with the Goldfeld and Katz–Sarnak conjectures for quadratic-twist families.

  I found no paper that states this exact corollary separately, which is unsurprising given how trivial it is. Its content is well known.
- **Search:** "quadratic twist family elliptic curve rank bounded finitely many twists heuristic Park Poonen Voight Wood" (standard mode).
- **Sources:** [PPVW arXiv 1602.01431](https://arxiv.org/abs/1602.01431), [ar5iv version](https://ar5iv.arxiv.org/html/1602.01431), [Poonen ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf), [Rubin–Silverberg, Ranks in families of quadratic twists (math/9912249)](https://arxiv.org/pdf/math/9912249), [Watkins et al. (1201.5407)](https://arxiv.org/pdf/1201.5407), [Iwasawa theory and ranks in quadratic twist families (2412.07308)](https://arxiv.org/pdf/2412.07308), [Ranks of Jacobians of twists of hyperelliptic curves (2612.01623)](https://arxiv.org/pdf/2612.01623).
- **Verdict:** not worth keeping. It is a decorative corollary obtained by restricting the hypothesis to one family.
