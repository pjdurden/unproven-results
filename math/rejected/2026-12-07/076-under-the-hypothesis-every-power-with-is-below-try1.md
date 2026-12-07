# Under the ℵ_ω hypothesis, every power κ^μ with κ, μ ≤ ℵ_ω is below ℵ_{ω₁}

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [076-under-the-hypothesis-every-power-with-is-below-try1.lean](076-under-the-hypothesis-every-power-with-is-below-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Take any cardinals κ and μ that are both at most ℵ_ω. Then κ^μ < ℵ_{ω₁}. This covers ℵ_ω^ℵ₀ (the number of countable sequences from ℵ_ω), ℵ_n^ℵ_ω for every n, and ℵ_ω^ℵ_ω. All of these powers sit below one fixed bound, ℵ_{ω₁}.

## How it follows from the hypothesis
Write A = ℵ_ω.
1. Raising a smaller base to the same power gives a smaller or equal result, so κ ≤ A gives κ^μ ≤ A^μ.
2. A is nonzero. When the base is nonzero, a larger exponent gives a larger or equal power, so μ ≤ A gives A^μ ≤ A^A.
3. Cantor's theorem gives A < 2^A, so A^A ≤ (2^A)^A.
4. Exponents multiply: (2^A)^A = 2^(A·A).
5. A is infinite, so A·A = A. Therefore 2^(A·A) = 2^A.
6. Steps 1 to 5 give κ^μ ≤ 2^A for all κ, μ ≤ A. The hypothesis says 2^A < ℵ_{ω₁} when A is a strong limit, so κ^μ < ℵ_{ω₁}.

## Why the hypothesis is needed
Taking κ = 2 and μ = ℵ_ω turns the Result back into the Hypothesis exactly; this is the `reverse` theorem below. So the two statements are equivalent, and proving the Result without the hypothesis would settle Shelah's open ℵ_ω problem. Without the hypothesis, ZFC only gives the bound ℵ_{ω₄} for these powers.

```lean
/-- If ℵ_ω is a strong limit, every power κ^μ with κ, μ ≤ ℵ_ω is below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ κ μ : Cardinal.{0},
      κ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      μ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
        κ ^ μ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim describes Result correctly. The κ = 0 and κ = 1 cases and the side remark about ℵ_{ω₄} don't change that. The Result is just the Hypothesis restated, so it isn't worth keeping.

- **Why it adds nothing:** For κ, μ ≤ A = ℵ_ω, we have κ^μ ≤ A^A = 2^A. This is a standard step in cardinal arithmetic. So "every κ^μ < ℵ_{ω₁}" is the same statement as "2^{ℵ_ω} < ℵ_{ω₁}". The writeup admits this itself: setting κ = 2 and μ = ℵ_ω gives back the Hypothesis exactly (its `reverse` theorem). Nothing new comes from the open part of the hypothesis. The Result is the Hypothesis plus a textbook inequality.
- **Why it's known:** Two things are already standard. First, every κ^μ with κ, μ ≤ ℵ_ω is at most 2^{ℵ_ω}. Second, Shelah's pcf theorem gives the ZFC bound: if ℵ_ω is a strong limit, then 2^{ℵ_ω} < ℵ_{ω₄}. The ℵ_{ω₁} version is Shelah's well-known open problem. Restating it for every power of this kind is not a new result.
- **Search:** "Shelah aleph_omega strong limit 2^aleph_omega < aleph_omega_4 conjecture aleph_omega_1". The Jech–Shelah paper "Possible pcf algebras" states the ℵ_{ω₄} bound. It also names "is it consistent that ℵ_ω is strong limit and 2^{ℵ_ω} > ℵ_{ω₁}" as a major open problem.

Sources:
- [Jech–Shelah, Possible pcf algebras (arXiv math/9412208)](https://arxiv.org/pdf/math/9412208)
- [Power set at ℵ_ω: On a theorem of Woodin (arXiv 1601.04141)](https://arxiv.org/pdf/1601.04141)
- [FOM: shelah](https://cs.nyu.edu/pipermail/fom/2000-August/004236.html)
- [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
