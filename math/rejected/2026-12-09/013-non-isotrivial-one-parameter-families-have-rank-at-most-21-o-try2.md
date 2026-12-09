# Non-isotrivial one-parameter families have rank at most 21 on all but finitely many rational fibres

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [013-non-isotrivial-one-parameter-families-have-rank-at-most-21-o-try2.lean](013-non-isotrivial-one-parameter-families-have-rank-at-most-21-o-try2.lean)

## Result
Take polynomials a(t), b(t) ∈ ℚ[t] for which a(t)³ and b(t)² are linearly independent over ℚ. This condition is equivalent to the j-invariant 6912a³/(4a³+27b²) of the family not being constant, so the elliptic surface y² = x³ + a(t)x + b(t) is non-isotrivial. Then only finitely many rational t give a smooth fibre E_t : y² = x³ + a(t)x + b(t) whose Mordell–Weil rank is greater than 21.

So every non-isotrivial elliptic surface over ℚ(t) has rank at most 21 on all its rational fibres except finitely many. No such bound is known for any family of this kind without assumptions. Combined with Silverman's specialization theorem, this would also force the rank over ℚ(t) of every non-isotrivial surface to be at most 21.

## How it follows from the hypothesis
1. Define jInv(W) = c₄³/Δ, using the convention x/0 = 0, so no ellipticity instance is needed. A change of variables scales c₄ by u⁻⁴ and Δ by u⁻¹², so jInv(C • W) = jInv(W).
2. For a short curve, c₄ = −48a and Δ = −16(4a³+27b²). So whenever 4a³+27b² ≠ 0, jInv · (4a³+27b²) = 6912a³.
3. Let S be the finite set from the hypothesis, and let J = jInv(S), which is a finite set of rationals.
4. Take t with a smooth fibre of rank > 21. The fibre is elliptic, so the hypothesis gives E ∈ S and a change of variables C with E_t = C • E. By step 1, jInv(E_t) = jInv(E) =: j₀ ∈ J.
5. By step 2, t is a root of p_{j₀} = (6912 − 4j₀)a³ − 27j₀b² ∈ ℚ[t].
6. Each p_{j₀} is nonzero. Otherwise linear independence forces 6912 − 4j₀ = 0 and 27j₀ = 0, which is impossible. So each p_{j₀} has only finitely many roots.
7. The set in question lies inside a finite union of finite root sets, so it is finite.

## Why the hypothesis is needed
Without the hypothesis, nothing is known that stops a single non-isotrivial family from having infinitely many fibres of rank ≥ 22. Any bound on fibre ranks that holds uniformly in t is open, and it is essentially as hard as the question of whether ranks are bounded at all. The hypothesis is the only source of finiteness here. Everything else (j-invariance, the computation for short models, finiteness of polynomial roots) is elementary algebra and does not say anything about ranks.

```lean
/-- The short Weierstrass curve `y^2 = x^3 + a x + b` over `ℚ`. -/
def shortCurve (a b : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := a, a₆ := b }

/-- The fibre at `t` of the family `y^2 = x^3 + a(t) x + b(t)`. -/
def fibre (a b : Polynomial ℚ) (t : ℚ) : WeierstrassCurve ℚ :=
  shortCurve (a.eval t) (b.eval t)

/-- For every non-isotrivial family `y^2 = x^3 + a(t) x + b(t)` (equivalently, `a^3` and `b^2`
linearly independent over `ℚ`), only finitely many rational `t` give a smooth fibre of
rank greater than 21. -/
def Result : Prop :=
  ∀ a b : Polynomial ℚ,
    (∀ c d : ℚ, Polynomial.C c * a ^ 3 + Polynomial.C d * b ^ 2 = 0 → c = 0 ∧ d = 0) →
    {t : ℚ | 4 * a.eval t ^ 3 + 27 * b.eval t ^ 2 ≠ 0 ∧
        (21 : Cardinal) < mwRank (fibre a b t)}.Finite
```

## Check report (separate AI call)
Lean did not accept a proof:
Proof.lean failed (line numbers include a 6-7 line header):
Proof.lean:13:58: error: unsolved goals
C : WeierstrassCurve.VariableChange ℚ
W : WeierstrassCurve ℚ
⊢ (C • W).c₄ = (↑C.u ^ 4)⁻¹ * W.c₄
Proof.lean:14:57: error: unsolved goals
C : WeierstrassCurve.VariableChange ℚ
W : WeierstrassCurve ℚ
h4 : (C • W).c₄ = ↑C.u⁻¹ ^ 4 * W.c₄
⊢ (C • W).Δ = (↑C.u ^ 12)⁻¹ * W.Δ
Proof.lean:24:88: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
Proof.lean:24:88: warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
Proof.lean:28:46: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
Proof.lean:28:46: warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
Proof.lean:67:8: warning: `Polynomial.finite_setOf_isRoot` has been deprecated: Use `Polynomial.finite_setOfPred_isRoot` instead

Hint: Replace the deprecated name:
  Polynomial.finite_setOfP̲r̲e̲d̲_isRoot

