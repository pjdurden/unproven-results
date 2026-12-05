# In a family y² = x³ + A(t)x + B(t) with non-constant j-invariant, only finitely many rational fibers have rank above 21

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [013-in-a-family-y-x-a-t-x-b-t-with-non-constant-j-invariant-only-try2.lean](013-in-a-family-y-x-a-t-x-b-t-with-non-constant-j-invariant-only-try2.lean)

## Result
Let A, B ∈ ℚ[t] be polynomials such that A³ and B² are linearly independent over ℚ. This is the same as saying the j-invariant j(t) = 1728·4A³/(4A³+27B²) of the family is not constant. Then there are only finitely many rational t for which the fiber E_t : y² = x³ + A(t)x + B(t) is an elliptic curve of Mordell–Weil rank greater than 21.

This would be a strong constraint. Silverman's specialization theorem says that in a non-isotrivial family, all but finitely many fibers have rank at least the generic rank of the family over ℚ(t). So the Result means that no such polynomial family over ℚ(t) can have generic rank 22 or more.

## How it follows from the hypothesis
1. For the short model y² = x³ + ax + b, c₄ = −48a and c₆ = −864b (lemmas `shortW_c₄`, `shortW_c₆`).
2. Under a change of variables with scaling u, c₄ becomes u⁻⁴c₄ and c₆ becomes u⁻⁶c₆. So for W = C•E, the quantity c₄(W)³c₆(E)² equals c₆(W)²c₄(E)³ (`c_inv`). If c₄(E) = c₆(E) = 0, then c₄(W) = c₆(W) = 0 (`c_zero`).
3. An elliptic curve cannot have c₄ = c₆ = 0, because 1728Δ = c₄³ − c₆² and Δ is a unit (`not_both_zero`).
4. The hypothesis gives a finite set S. For each E ∈ S, form the polynomial p_E = (−48)³c₆(E)²·A³ − 864²c₄(E)³·B² (`jpoly`). For each such E, the set of roots of p_E, taken only when p_E ≠ 0, is finite.
5. Take a rational t where E_t is elliptic with rank > 21. The hypothesis gives E ∈ S and a change of variables C with E_t = C•E. Steps 1 and 2 show that t is a root of p_E. If p_E were the zero polynomial, linear independence would force c₄(E) = c₆(E) = 0. Step 2 would then give c₄(E_t) = c₆(E_t) = 0, which contradicts step 3. So t is in the finite union from step 4.

## Why the hypothesis is needed
Without the hypothesis, nothing rules out a non-isotrivial family with generic rank 22 or more. For such a family, Silverman's specialization theorem would make all but finitely many fibers have rank above 21, and the Result would fail. Showing that no such family exists is an open problem, and it is the kind of uniform rank bound that only the hypothesis supplies. The argument above turns "finitely many isomorphism classes" into "finitely many parameter values" for every non-isotrivial family at the same time. It does this by checking that each fixed curve E meets the family in only finitely many fibers. That step uses the invariance of c₄³ : c₆², the relation 1728Δ = c₄³ − c₆², and the fact that a nonzero polynomial has finitely many roots.

```lean
/-- The short Weierstrass curve `y² = x³ + a x + b`. -/
def shortW (a b : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

/-- The fiber at `t` of the family `y² = x³ + A(t) x + B(t)`. -/
def fiber (A B : Polynomial ℚ) (t : ℚ) : WeierstrassCurve ℚ :=
  shortW (A.eval t) (B.eval t)

/-- In a family `y² = x³ + A(t) x + B(t)` whose `j`-invariant is non-constant
(`A³` and `B²` linearly independent over `ℚ`), only finitely many rational fibers are
elliptic curves of rank greater than 21. -/
def Result : Prop :=
  ∀ A B : Polynomial ℚ,
    (∀ α β : ℚ, Polynomial.C α * A ^ 3 = Polynomial.C β * B ^ 2 → α = 0 ∧ β = 0) →
    Set.Finite {t : ℚ | (fiber A B t).IsElliptic ∧ (21 : Cardinal) < mwRank (fiber A B t)}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says what `Result` says. "A³ and B² linearly independent over ℚ" is the same as "j is non-constant". If A = 0 or B = 0, the pair is dependent, and those are exactly the j = 0 and j = 1728 cases. If A and B are both nonzero, independence means A³/B² is not constant, which means j is not constant. "Rank > 21" is read as a cardinal rank of a finitely generated group, which is harmless. The remark about Silverman specialization and generic rank is commentary, and it is correct. Two small points: the Result covers only polynomial short-Weierstrass families, though any family over ℚ(t) can be rescaled into that form, so nothing is lost. The Lean hypothesis also counts classes up to ℚ-isomorphism, which is the right reading of "finitely many curves".
- **From the wild part: no.** The Result is just a weaker form of the hypothesis. The hypothesis says only finitely many ℚ-isomorphism classes have rank > 21. The Result restricts that to the fibers of one non-isotrivial family, and the only extra fact it needs is routine: a fixed curve E is isomorphic to only finitely many fibers of a non-isotrivial family. That is the elementary c₄³ : c₆² invariance plus "a nonzero polynomial has finitely many roots". This is the standard textbook observation that a fixed j-value occurs at only finitely many t. So the bridge from hypothesis to Result carries no mathematical content of its own. All the depth sits in the hypothesis, and the Result is that hypothesis applied to fibers of a family. Under the rubric, a special case or weakening counts as NO.
- **Novelty: folklore.** "A uniform bound on ranks over ℚ implies a bound on the generic rank of non-isotrivial families over ℚ(t)", via Silverman specialization, is the standard argument for why Elkies-type families over ℚ(t) are interesting. The "finitely many fibers" refinement adds nothing beyond the finite-fiber fact above. My search did not find this exact statement written as a theorem, but it is the obvious corollary of the PPVW prediction (if ranks over ℚ are uniformly bounded, the same bound applies to families). I found no non-trivial new content. Searches: "uniform boundedness rank elliptic curves implies bound generic rank families over Q(t) non-isotrivial finitely many fibers". Background found: Silverman specialization; it is open whether the rank of non-constant curves over C(T) is bounded; Battistoni–Bettin–Delaunay rank bounds for specific families; Shioda's rank formula for rational elliptic surfaces.
- **Verdict:** not worth keeping. It is a correct but trivial weakening of the hypothesis.

Sources:
- [PPVW, arXiv:1602.01431](https://arxiv.org/abs/1602.01431)
- [Three lectures on elliptic surfaces and curves of high rank (Elkies), arXiv:0709.2908](https://arxiv.org/pdf/0709.2908)
- [On the typical rank of elliptic curves over Q(T), arXiv:2109.00745](https://arxiv.org/pdf/2109.00745)
- [Ranks of elliptic curves over Q(T) of small degree in T, arXiv:2109.00738](https://arxiv.org/pdf/2109.00738)
- [Low rank specializations of elliptic surfaces, arXiv:2408.02419](https://arxiv.org/html/2408.02419v1)
