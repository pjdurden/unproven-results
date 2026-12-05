# Mordell curves of rank above 21 fall into finitely many sixth-power classes

- Hypothesis: #13 All but finitely many elliptic curves have rank at most 21 ([file](../../hypotheses/013-all-but-finitely-many-elliptic-curves-have-rank-at-most-21.md), [Lean](../../formal/H013.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [013-mordell-curves-of-rank-above-21-fall-into-finitely-many-sixt-try1.lean](013-mordell-curves-of-rank-above-21-fall-into-finitely-many-sixt-try1.lean)

## Result
Look at the Mordell curves E_d : y² = x³ + d with d a nonzero rational. There is a finite set T of rationals with this property: whenever E_d has Mordell–Weil rank greater than 21, d = u⁶·e for some e in T and some nonzero rational u.

So up to sixth powers, only finitely many values of d give a Mordell equation y² = x³ + d with more than 21 independent rational points. Rescaling d by u⁶ gives an isomorphic curve and leaves the rank unchanged.

## How it follows from the hypothesis
1. The curve E_d has a₁ = a₂ = a₃ = a₄ = 0 and a₆ = d. Its discriminant is Δ = -432 d², which is nonzero when d ≠ 0, so E_d is elliptic. Its invariant c₆ equals -864 d.
2. Take the finite set S from the hypothesis and let T = { -c₆(E)/864 : E ∈ S }. T is finite because it is the image of a finite set.
3. Suppose d ≠ 0 and E_d has rank greater than 21. By step 1, E_d is elliptic. The hypothesis then gives some E ∈ S and an admissible change of variables C with E_d = C • E.
4. A change of variables with scaling unit u₀ multiplies c₆ by u₀⁻⁶ (Mathlib's `variableChange_c₆`). Applying c₆ to both sides of E_d = C • E gives -864 d = u₀⁻⁶ · c₆(E).
5. Solving for d gives d = (u₀⁻¹)⁶ · (-c₆(E)/864). Here u₀⁻¹ ≠ 0, and -c₆(E)/864 lies in T.

## Why the hypothesis is needed
Mathlib does not prove Mordell–Weil, so it cannot compute the rank of any specific curve. Proving the Result without the hypothesis would mean showing that all but finitely many sixth-power classes of d give a curve y² = x³ + d of rank at most 21. Nobody knows how to prove a uniform rank bound like that, even for this single one-parameter family. In the proof, the hypothesis supplies the one fact that cannot be computed: high rank forces the curve to be isomorphic to one of finitely many fixed curves. The c₆ invariant then turns "finitely many isomorphism classes" into "finitely many sixth-power classes of d".

```lean
/-- The Mordell curve `y² = x³ + d`. -/
def mordell (d : ℚ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := d }

/-- Mordell curves `y² = x³ + d` of rank greater than 21 lie in finitely many classes of `d`
modulo sixth powers. -/
def Result : Prop :=
  ∃ T : Finset ℚ, ∀ d : ℚ, d ≠ 0 → (21 : Cardinal) < mwRank (mordell d) →
    ∃ e ∈ T, ∃ u : ℚ, u ≠ 0 ∧ d = u ^ 6 * e
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says: there is a finite set T, and every nonzero d with rank(E_d) > 21 has the form u⁶·e with e in T and u ≠ 0. The remark that E_{u⁶d} ≅ E_d is a true side comment and doesn't add anything to the claim.
- **From wild: NO.** Result is the hypothesis restricted to the Mordell family. The proof plugs the hypothesis in once and then does bookkeeping: E_d is elliptic, a change of variables scales c₆ by u⁻⁶, so finitely many isomorphism classes become finitely many sixth-power classes of d. That step is standard and was known before. No new idea is combined with the wild part. This is exactly the "special case / instantiated" situation the rules say to reject. The open content of Result is just the open content of the hypothesis, narrowed to a subfamily.
- **Novelty: KNOWN.** Park–Poonen–Voight–Wood predict that only finitely many curves over Q have rank > 21. Restricting that to any family, such as y² = x³ + d with d taken mod sixth powers, is an immediate consequence that people treat as already implied. Separately, boundedness of rank for the Mordell family alone has been discussed, conditionally on Lang-type conjectures, in Yamagishi-style arguments. I did not confirm that paper's exact status. I found no source stating the "> 21 for Mordell curves" version on its own, because it's an obvious corollary and not a result anyone would publish.
- **Verdict:** Not worth keeping. It's a direct specialization that adds no mathematical content beyond the hypothesis.

Sources:
- [Park–Poonen–Voight–Wood, arXiv:1602.01431](https://arxiv.org/abs/1602.01431)
- [Poonen, ICM 2018 survey](https://math.berkeley.edu/~poonen/papers/icm2018.pdf)
- [On the Rank of Jacobian Varieties of the Curves y^s=ax^r+b, arXiv:2510.27109](https://arxiv.org/pdf/2510.27109)
- [On Bounds and Diophantine Properties of Elliptic Curves, arXiv:2407.09558](https://arxiv.org/html/2407.09558v1)
- [A parametrised family of Mordell curves, arXiv:1604.02693](https://arxiv.org/pdf/1604.02693)
