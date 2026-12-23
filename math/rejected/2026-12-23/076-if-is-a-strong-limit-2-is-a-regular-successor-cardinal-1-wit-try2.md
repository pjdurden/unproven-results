# If ℵ_ω is a strong limit, 2^(ℵ_ω) is a regular successor cardinal ℵ_{α+1} with α countable

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-2-is-a-regular-successor-cardinal-1-wit-try2.lean](076-if-is-a-strong-limit-2-is-a-regular-successor-cardinal-1-wit-try2.lean)

## Result
Assume ℵ_ω is a strong limit cardinal. Then 2^(ℵ_ω) is a regular cardinal, and it equals ℵ_{α+1} for some ordinal α with ω ≤ α < ω₁. So the power set of ℵ_ω is a successor aleph, and its index is a countable successor ordinal.

ZFC alone does not give this. König's theorem only says that cf(2^(ℵ_ω)) > ℵ_ω. That still allows a singular value ℵ_λ with cf(λ) > ℵ_ω, for example λ = ω_{ω+1}. It also allows values whose index is uncountable.

## How it follows from the hypothesis
1. Let κ = ℵ_ω and c = 2^κ. Cantor's theorem gives κ < c, so c is infinite. Every infinite cardinal is an aleph, so c = ℵ_β for some ordinal β.
2. The hypothesis gives ℵ_β < ℵ_{ω₁}, so β < ω₁. Since ℵ_ω < ℵ_β, we also get ω < β.
3. Every ordinal β is 0, a successor, or a limit. β = 0 is impossible because ω < β.
4. Suppose β is a limit. Then cf(ω_β) = cf(β) ≤ |β| ≤ ℵ₀, so cf(c) ≤ ℵ₀. König's inequality c < c^{cf(c)} then gives c < c^{ℵ₀} = 2^{κ·ℵ₀} = 2^κ = c, which is a contradiction.
5. So β = α + 1, with ω ≤ α and α < α + 1 < ω₁. Every successor aleph is regular, so c is regular.

## Why the hypothesis is needed
The hypothesis puts the index β below ω₁, so β is countable. A countable limit β has countable cofinality, and König's theorem rules that case out. Without the bound, β could be a limit ordinal of cofinality above ℵ_ω. Then 2^(ℵ_ω) = ℵ_β would be a singular cardinal that König's theorem allows. The countable bound on α also has no ZFC proof in Mathlib.

```lean
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is a regular cardinal and equals
ℵ_{α+1} for some countable ordinal α ≥ ω. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    Cardinal.IsRegular ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})) ∧
    ∃ α : Ordinal.{0}, Ordinal.omega0 ≤ α ∧ α < (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Cardinal.aleph.{0} (α + 1)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English text says what the Lean Result says. It claims nothing extra. The trouble is that the Result adds almost nothing beyond the hypothesis.

1. **Regularity and "successor" are already ZFC theorems.** The writeup says "ZFC alone does not give this." That is false. In ZFC, if ℵ_ω is a strong limit, then 2^ℵ_ω = ℵ_ω^ℵ₀ = max pcf{ℵ_n : n<ω}. A max pcf is always a regular cardinal. Shelah's theorem also gives 2^ℵ_ω < ℵ_{ω₄}. Any regular cardinal between ℵ_ω and ℵ_{ω₄} must be a successor, because a regular limit cardinal is weakly inaccessible and none can lie in that range. So ZFC alone already gives 2^ℵ_ω = ℵ_{α+1} with α < ω₄, and it is regular. The writeup's step 4 only reproves this weak fact, using König's theorem instead of pcf.

2. **The only new part is the hypothesis itself.** The one thing that comes from the conjecture is "α < ω₁." That is the hypothesis 2^ℵ_ω < ℵ_{ω₁} restated with ℵ_β written as ℵ_{α+1}. Adding a known ZFC fact to a restatement of the hypothesis does not make the hypothesis do real work.

3. **Consistency results show nothing stronger is hidden here.** Every value 2^ℵ_ω = ℵ_{ω+β+1} with β < ω₁ is known to be consistent, assuming large cardinals. So the Result is exactly the hypothesis plus the regular-successor fact from point 1, with nothing extra.

4. **Searches.** I ran one search for "aleph_omega strong limit 2^aleph_omega = max pcf regular cardinal Shelah aleph_omega^aleph_0". It confirmed the identity 2^ℵ_ω = max pcf{ℵ_n}, the bound below min(ℵ_{(2^ℵ₀)^+}, ℵ_{ω₄}), and that the ℵ_{ω₁} question is still open. Sources:
- [arXiv math/0406441](https://arxiv.org/pdf/math/0406441)
- [arXiv math/0203081](https://arxiv.org/pdf/math/0203081)
- [arXiv math/9201251](https://ar5iv.arxiv.org/html/math/9201251)
- [arXiv math/9412208](https://arxiv.org/pdf/math/9412208)
- [arXiv math/9906113](https://arxiv.org/pdf/math/9906113)
- [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)

Verdict: not worth keeping.
