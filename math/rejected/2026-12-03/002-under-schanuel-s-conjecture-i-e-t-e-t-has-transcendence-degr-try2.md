# Under Schanuel's conjecture, ℚ(i, π, e, t, e^t) has transcendence degree at least 3 for every irrational real t

- Hypothesis: #2 Schanuel's conjecture ([file](../../hypotheses/002-schanuel-s-conjecture.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [002-under-schanuel-s-conjecture-i-e-t-e-t-has-transcendence-degr-try2.lean](002-under-schanuel-s-conjecture-i-e-t-e-t-has-transcendence-degr-try2.lean)

## Result
For every irrational real number t, the subfield of ℂ generated over ℚ by i, π, e, t and e^t has transcendence degree at least 3.

Here is what this says in plain terms. For any irrational t, the five numbers i, π, e, t, e^t satisfy so few polynomial relations over ℚ that three of them, or three rational expressions in them, are algebraically independent. Take t = π: the field is ℚ(i, π, e, e^π). Unconditionally, Nesterenko's theorem gives only two independent elements (π and e^π). Another consequence: t and e^t can never both be algebraic over ℚ(e, π). For example, e^{√2} is transcendental over ℚ(e, π, √2).

The condition on t is sharp. If t is rational, then t is in ℚ and e^t is algebraic over ℚ(e). The field is then algebraic over ℚ(π, e), so its transcendence degree is at most 2.

## How it follows from the hypothesis
1. Let z = (1, t, iπ). This family is linearly independent over ℚ. Suppose a + b t + c iπ = 0 with a, b, c rational. The imaginary part gives cπ = 0, so c = 0. The real part gives a + b t = 0. If b ≠ 0, then t = -a/b would be rational, which is false. So b = 0, and then a = 0. (Lemma `piZ_linInd`.)
2. Apply the hypothesis with n = 3 to z. It gives three algebraically independent complex numbers f₁, f₂, f₃ in ℚ(1, t, iπ, e, e^t, e^{iπ}).
3. Every generator of that field lies in F = ℚ(i, π, e, t, e^t). The number iπ is the product i·π, and e^{iπ} = -1. So the Schanuel field is contained in F. (Lemma `gens_sub` and `adjoin_le_iff`.)
4. So f₁, f₂, f₃ are elements of F. They stay algebraically independent there, because the inclusion F → ℂ is an injective ℚ-algebra map (`AlgebraicIndependent.of_comp`).
5. An algebraically independent family indexed by Fin 3 forces 3 = #(Fin 3) ≤ trdeg_ℚ F (`AlgebraicIndependent.cardinalMk_le_trdeg`).

## Why the hypothesis is needed
Every known unconditional transcendence theorem misses at least one of the two numbers e and π, or treats only exponentials of algebraic numbers. This covers Hermite–Lindemann, Lindemann–Weierstrass, Gelfond–Schneider, Baker and Nesterenko. For t = π, the Result says ℚ(π, e, e^π) has transcendence degree 3. That is open: Nesterenko proves only that π and e^π are algebraically independent. For t = √2, the Result says e^{√2} is transcendental over ℚ(e, π, √2), which is also open. No current method gives a lower bound of 3 that holds for every irrational t. The Schanuel bound for n = 3 is what supplies it.

```lean
/-- The generators `i, π, e, t, e^t`, viewed in `ℂ`. -/
def piExpGens (t : ℝ) : Set ℂ :=
  {Complex.I, (Real.pi : ℂ), Complex.exp 1, (t : ℂ), Complex.exp (t : ℂ)}

/-- The field `ℚ(i, π, e, t, e^t)` inside `ℂ`. -/
def piExpField (t : ℝ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (piExpGens t)

/-- For every irrational real `t`, the field `ℚ(i, π, e, t, e^t)` has transcendence
degree at least `3` over `ℚ`. -/
def Result : Prop :=
  ∀ t : ℝ, Irrational t → (3 : Cardinal) ≤ Algebra.trdeg ℚ (piExpField t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:
- **Match:** The English "Result" section says what the Lean `Result` says: for every irrational real t, trdeg_ℚ ℚ(i, π, e, t, e^t) ≥ 3. It adds nothing. The title's "Under Schanuel's conjecture" describes how it was derived, not part of the claim. The extra remarks also hold up. The rational case does give at most 2, so the irrationality condition is needed. For t = π, the claim would make π, e and e^π algebraically independent, which would give the open result that e and π are algebraically independent. So the Result is not known unconditionally.
- **From the wild part:** This is a direct special case of Schanuel. The proof plugs in n = 3 and z = (1, t, iπ), checks that these are linearly independent over ℚ (easy), notes that e^{iπ} = −1 and that iπ lies in the field, and reads off the answer. That is the textbook trick behind "Schanuel ⇒ e and π are algebraically independent," which uses (1, iπ), with one extra irrational t added. It does depend on the conjecture, but only by plugging in values and using the field containment, with no structural idea beyond that. Your instructions say to answer NO when the hypothesis is used in an instantiated way or the result is a special case, so the answer is NO. It is a routine exercise and not worth keeping as a result.
- **Novelty:** I ran one search for Schanuel consequences involving (1, t, iπ) and e^t. No source states this exact formulation; the search tool's own summary called it its own derivation. The standard corollary using (1, iπ) appears in the Wikipedia article and in the "Some consequences of Schanuel's Conjecture" paper (arXiv 0804.3550). Adding t is a one-line extension of that, folklore-level, so "NOT FOUND" means not written down, not new.

Sources:
- [Schanuel's conjecture (Wikipedia)](https://www.wikipedia.org/wiki/Schanuel%27s_conjecture)
- [Some consequences of Schanuel's Conjecture (arXiv 0804.3550)](https://arxiv.org/pdf/0804.3550)
- [AWS 2008 Project (ar5iv)](https://ar5iv.arxiv.org/html/0804.3550)
- [nLab: Schanuel's conjecture](https://ncatlab.org/nlab/show/Schanuel%27s%2Bconjecture)
