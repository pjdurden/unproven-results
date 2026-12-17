# If ℵ_ω is a strong limit, 2^(ℵ_ω) is a regular successor cardinal

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-2-is-a-regular-successor-cardinal-try2.lean](076-if-is-a-strong-limit-2-is-a-regular-successor-cardinal-try2.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then 2^(ℵ_ω) is a successor cardinal. It equals c⁺ for some infinite cardinal c, so it is also a regular cardinal. In particular, 2^(ℵ_ω) cannot be a singular cardinal or a weakly inaccessible cardinal.

## How it follows from the hypothesis
Write κ = ℵ_ω and d = 2^κ. The key lemma is stated for any cardinal κ ≥ ℵ₁.

1. **Exponent identity.** d^κ = 2^(κ·κ) = 2^κ = d, because κ·κ = κ for infinite κ.
2. **König step.** Suppose cf(d) ≤ κ. König's inequality (Mathlib's `lt_power_cof_ord`) gives d < d^cf(d). Since d^cf(d) ≤ d^κ = d, this gives d < d, a contradiction. So cf(d) > κ.
3. **Finding the aleph index.** The hypothesis gives d < ℵ_Ω with Ω = ω₁. Let γ be the least ordinal with d < ℵ_γ.
   - γ ≠ 0, because d > ℵ₀.
   - γ is not a limit ordinal. Otherwise ℵ_γ = sup of ℵ_a over a < γ, and minimality of γ would force this supremum to be at most d.
   - So γ = δ + 1. Then ℵ_δ ≤ d < ℵ_{δ+1} = (ℵ_δ)⁺, which gives d = ℵ_δ with δ < ω₁.
4. **Case split on the index β = δ.**
   - **β = 0.** Then d = ℵ₀, which contradicts d > ℵ₀.
   - **β is a successor δ' + 1.** Then d = (ℵ_δ')⁺. This is a successor cardinal, and it is regular by `isRegular_succ`.
   - **β is a limit ordinal.** Then cf(d) = cf(ω_β) = cf(β) ≤ |β|. Since β < ω₁, we get |β| < ℵ₁ ≤ ℵ_ω = κ. This contradicts step 2.

## Why the hypothesis is needed
König's theorem only says cf(2^(ℵ_ω)) > ℵ_ω. That alone still allows 2^(ℵ_ω) to be a singular cardinal whose cofinality exceeds ℵ_ω, for example ℵ_λ with λ = ω_{ω+1}. The hypothesis puts the aleph index of 2^(ℵ_ω) below ω₁. Every limit ordinal below ω₁ has countable cofinality, so none of those singular values can occur. Without the cap, ruling them out needs pcf-type bounds that Mathlib does not have. This proof uses only the cap and König.

```lean
/-- If ℵ_ω is a strong limit cardinal, then 2^(ℵ_ω) is a regular cardinal and is the
successor of some cardinal (so it is neither singular nor a limit cardinal). -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    Cardinal.IsRegular ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0}) ∧
      ∃ c : Cardinal.{0},
        (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} = Order.succ c
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what Result says: if ℵ_ω is a strong limit, then 2^ℵ_ω is regular and equals succ c for some c. The English adds that c is infinite. Lean doesn't state that, but it follows trivially, because succ of a finite c is finite. The "in particular" sentence (not singular, not weakly inaccessible) is just a restatement. No real overclaim.
- **From wild: no.** Result is already a theorem of ZFC. Shelah's unconditional pcf theorem says that if ℵ_ω is a strong limit, then 2^ℵ_ω < ℵ_{ω_4}. Run the submission's own König argument against that bound:
  - Write 2^ℵ_ω = ℵ_α with α < ω₄.
  - If α were a limit ordinal, cf(ℵ_α) = cf(α) would be one of ω, ω₁, ω₂, ω₃. All of these are ≤ ℵ₃ < ℵ_ω.
  - König says cf(2^ℵ_ω) > ℵ_ω, so that's a contradiction. Hence α is a successor and 2^ℵ_ω is a regular successor cardinal.

  The submission's "Why the hypothesis is needed" section says that without the cap, values like ℵ_λ with λ = ω_{ω+1} can't be excluded. That's wrong: the known ω₄ bound already excludes them. The open ω₁ cap only stands in for a pcf bound that Mathlib doesn't have. Any cap of the form ℵ_γ with |γ| < ℵ_ω would do, and the ω₄ bound is one such cap. So the Result shows a gap in Mathlib's library, not a consequence of the open conjecture.
- **Novelty.** Shelah's ℵ_{ω₄} theorem is standard. The step from it to "2^ℵ_ω is a successor" is a routine corollary using König. I found nothing new here.
- **Verdict:** don't keep it. It's a consequence of a known theorem dressed up as a consequence of the conjecture.

Sources:
- [Jech–Shelah (arXiv math/9201251)](https://arxiv.org/pdf/math/9201251.pdf)
- [Shelah's bounds at ℵ_ω (arXiv 2612.14263)](https://arxiv.org/pdf/2612.14263)
- [Jech, ω₄ preprint](https://personal.science.psu.edu/txj1/preprints/omega4.pdf)
- [The A,B,C of pcf (arXiv math/9512201)](https://arxiv.org/pdf/math/9512201)
- [Wikipedia: pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
