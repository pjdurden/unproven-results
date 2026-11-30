# If ℵ_ω is a strong limit, then 2^(ℵ_ω) is a successor cardinal, and so it is regular

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-then-2-is-a-successor-cardinal-and-so-i-try2.lean](076-if-is-a-strong-limit-then-2-is-a-successor-cardinal-and-so-i-try2.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then 2^(ℵ_ω) is a successor cardinal: there is an infinite cardinal κ with 2^(ℵ_ω) = κ⁺. So 2^(ℵ_ω) is a regular cardinal.

## How it follows from the hypothesis
1. Let L = ℵ_ω. L is infinite, and Cantor's theorem gives L < 2^L. So 2^L is infinite and equals ℵ_γ for some ordinal γ.
2. The hypothesis gives ℵ_γ = 2^L < ℵ_{ω₁}. Aleph is strictly monotone, so γ < ω₁. Then γ is a countable ordinal, so |γ| ≤ ℵ₀.
3. König's theorem in Mathlib (`lt_cof_ord_power`) gives L < cf(2^L).
4. Every ordinal γ is 0, a successor, or a limit. We check each case.
5. If γ = 0, then 2^L = ℵ₀ ≤ L < 2^L, which is impossible.
6. If γ is a limit, the map γ ↦ ω_γ is normal, so cf(ℵ_γ) = cf(γ) ≤ |γ| ≤ ℵ₀ ≤ L. This contradicts step 3.
7. So γ = β + 1, and 2^L = ℵ_{β+1} = (ℵ_β)⁺. The successor of an infinite cardinal is regular.

## Why the hypothesis is needed
In ZFC, Cantor's and König's theorems only show that 2^(ℵ_ω) has cofinality above ℵ_ω. They do not rule out a weakly inaccessible value. They also do not rule out a limit cardinal ℵ_δ with cf(δ) > ℵ_ω. To exclude these cases you need an upper bound on 2^(ℵ_ω) that is low enough that every limit aleph below it has small cofinality. The hypothesis gives such a bound: every limit aleph below ℵ_{ω₁} has countable cofinality, and König's lower bound rules each one out. The only other known route is Shelah's pcf bound ℵ_{ω₄}, which Mathlib does not have. The Result is strictly weaker than the hypothesis, because the value ℵ_{ω₁+1} is consistent with the Result.

```lean
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is the successor of an infinite cardinal,
and in particular it is a regular cardinal. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Order.succ κ ∧
      Cardinal.IsRegular ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Lean Result says there is a κ with ℵ₀ ≤ κ, 2^(ℵ_ω) = succ κ, and 2^(ℵ_ω) regular. The English says "successor of an infinite cardinal, hence regular." These say the same thing and the English adds nothing.
- **FROM_WILD:** The Result is already a ZFC theorem, so its truth does not depend on the open hypothesis. Shelah's pcf bound is a ZFC theorem: if ℵ_ω is a strong limit, then 2^(ℵ_ω) < ℵ_{ω₄}. The proof's own steps 1–7 then go through with ω₄ in place of ω₁:
  - Write 2^(ℵ_ω) = ℵ_γ with γ < ω₄.
  - If γ is a limit, then cf(ℵ_γ) = cf(γ) ≤ ℵ₃ < ℵ_ω. König requires cf(2^(ℵ_ω)) > ℵ_ω, so this is a contradiction.
  - γ = 0 is impossible.
  - So γ is a successor, and 2^(ℵ_ω) is a successor cardinal and therefore regular.
  
  The bound below ℵ_{ω₁} is used only as "every limit aleph below the bound has cofinality below ℵ_ω." The proven ℵ_{ω₄} bound already gives that. The submission's own "Why the hypothesis is needed" section admits pcf is the other route and argues only that Mathlib lacks it. A gap in the formal library does not make the result rest on the open problem. The sentence "In ZFC… they do not rule out a weakly inaccessible value" is misleading: ZFC plus Shelah's theorem does rule that out. Using the hypothesis here is a convenience, not a necessity. The result is a straightforward corollary of a known theorem, so it is not worth keeping.
- **NOVELTY:** This is a routine consequence of Shelah's 2^(ℵ_ω) < ℵ_{ω₄} (Shelah 1989, *Cardinal Arithmetic*). The proof needs only that bound plus König's theorem and the fact that cf(ℵ_δ) = cf(δ) for limit δ. Search: "Shelah aleph_omega strong limit 2^aleph_omega < aleph_{omega_4} pcf theorem."

Sources:
- [PCF theory – Wikipedia](https://www.wikipedia.org/wiki/PCF_theory)
- [Shelah, arXiv math/9201251](https://arxiv.org/pdf/math/9201251.pdf)
- [Jech–Shelah, Possible pcf algebras](https://arxiv.org/pdf/math/9412208)
- [Penn State expository note on ω₄ bound](https://personal.science.psu.edu/txj1/preprints/omega4.pdf)
- [The A,B,C of pcf](https://arxiv.org/pdf/math/9512201)
