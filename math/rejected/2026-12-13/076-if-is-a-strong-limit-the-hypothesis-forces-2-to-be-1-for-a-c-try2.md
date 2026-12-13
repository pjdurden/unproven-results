# If ℵ_ω is a strong limit, the hypothesis forces 2^(ℵ_ω) to be ℵ_{α+1} for a countable ordinal α

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-the-hypothesis-forces-2-to-be-1-for-a-c-try2.lean](076-if-is-a-strong-limit-the-hypothesis-forces-2-to-be-1-for-a-c-try2.lean)

## Result
Assume ℵ_ω is a strong limit cardinal. Then 2^(ℵ_ω) is a successor cardinal: it equals ℵ_{α+1} for some countable ordinal α (α < ω₁).

So under the hypothesis, the continuum function at ℵ_ω cannot take a limit cardinal as its value. The value is exactly one step above some ℵ_α with α countable.

## How it follows from the hypothesis
1. Write κ = ℵ_ω and c = 2^κ. By Cantor's theorem, ℵ₀ ≤ κ < c. Since κ·κ = κ, we get c^κ = 2^(κ·κ) = c.
2. Since c is infinite, c = ℵ_γ for some ordinal γ. The hypothesis gives ℵ_γ < ℵ_{ω₁}, so γ < ω₁ and card(γ) ≤ ℵ₀.
3. Every ordinal γ is 0, a successor, or a limit. If γ = 0, then c = ℵ₀, which contradicts ℵ₀ ≤ κ < c. If γ = β+1, then β < γ < ω₁ and c = ℵ_{β+1}, which is the claim.
4. Now suppose γ is a limit ordinal. Apply König's inequality (`Cardinal.sum_lt_prod`) to the family ℵ_β < c for β < γ. This gives Σ_{β<γ} ℵ_β < Π_{β<γ} c = c^{card γ}.
5. Upper bound: card γ ≤ ℵ₀ ≤ κ, so c^{card γ} ≤ c^κ = c.
6. Lower bound: c ≤ Σ_{β<γ} ℵ_β. Suppose the sum s were smaller than c. Then max(s, ℵ₀) = ℵ_β for some β < γ. Since γ is a limit, β+1 < γ, so ℵ_{β+1} is one of the terms of the sum. That gives ℵ_{β+1} ≤ s ≤ ℵ_β, which is impossible.
7. Steps 4 to 6 give c < c, a contradiction, so the limit case cannot happen. The index set Iio γ lives in `Type 1`, so the sums are taken one universe up and moved back down with `lift`.

## Why the hypothesis is needed
ZFC alone gives no upper bound on 2^(ℵ_ω) that puts it below a cardinal of countable index. The only general constraint is König's theorem: cf(2^(ℵ_ω)) > ℵ_ω. That still allows 2^(ℵ_ω) = ℵ_γ for many limit ordinals γ, for example limits of uncountable cofinality, and nothing in Mathlib rules them out.

The hypothesis gives γ < ω₁. Every countable limit ordinal has countable cofinality, and the König argument in steps 4 to 6 needs exactly that to rule out the limit case. Shelah's proven ℵ_{ω₄} bound would also give the successor conclusion, but that theorem is not in Mathlib. Without the hypothesis, the claim that α is countable cannot be proved at all.

```lean
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) = ℵ_{α+1} for some countable ordinal α. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ α : Ordinal.{0}, α < (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) =
        Cardinal.aleph.{0} (Order.succ α)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what the Lean Result says and nothing more: assuming ℵ_ω is a strong limit, 2^(ℵ_ω) = ℵ_{α+1} for some α < ω₁. One side remark in the write-up is misleading. "ZFC alone gives no upper bound … below a cardinal of countable index" is true, but Shelah's ZFC theorem already caps 2^(ℵ_ω) below ℵ_{ω₄}. This does not affect the match.
- **Not from the wild part.** The Result is just the Hypothesis restated.
  - Result ⇒ Hypothesis is immediate, since α+1 < ω₁.
  - Hypothesis ⇒ Result only adds "the index is a successor". That follows from König's theorem: cf(2^κ) > κ. If 2^(ℵ_ω) = ℵ_γ with γ a countable limit, then cf(ℵ_γ) = ℵ₀ ≤ ℵ_ω, which is impossible.
  - So the two statements are equivalent given ZFC. The wild input is used only to say γ < ω₁, which is exactly what the hypothesis states.
  - The successor part is not new either. When ℵ_ω is a strong limit, ZFC already gives 2^(ℵ_ω) = ℵ_ω^(ℵ₀) = max pcf{ℵ_n}. That is a regular cardinal below ℵ_{ω₄}, so it cannot be a weak inaccessible and must be a successor ℵ_{α+1} with α < ω₄.
  - The only new content is "α countable", and that is the hypothesis itself.
- **Searches.** One query: "Shelah aleph_omega strong limit 2^aleph_omega < aleph_{omega_4} pcf cofinality König".
  - https://arxiv.org/pdf/math/9412208 (Jech–Shelah, "Possible pcf algebras"): 2^(ℵ_ω) < min(ℵ_{(2^ℵ₀)^+}, ℵ_{ω₄}).
  - https://arxiv.org/pdf/1601.04141 ("Power set at ℵ_ω: on a theorem of Woodin"): states the same bound.
  - https://arxiv.org/pdf/math/9201251 (Shelah, "Cardinal Arithmetic for Skeptics"): if ℵ_δ is a strong limit, 2^(ℵ_δ) = ℵ_δ^(cf δ).
  - https://arxiv.org/pdf/math/0406441: if ℵ_ω is a strong limit, 2^(ℵ_ω) = max pcf{ℵ_n}, a regular cardinal.
  - https://en.wikipedia.org/wiki/Pcf_theory (the source cited in the hypothesis).
  - None of these sources mention König's theorem in this setting. The König step is a standard textbook fact, not a sourced finding.
- **Verdict: not worth keeping.** It is a trivial reformulation of the hypothesis.
