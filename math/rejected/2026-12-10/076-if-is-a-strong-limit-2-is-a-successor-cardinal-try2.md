# If ℵ_ω is a strong limit, 2^(ℵ_ω) is a successor cardinal

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-2-is-a-successor-cardinal-try2.lean](076-if-is-a-strong-limit-2-is-a-successor-cardinal-try2.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then 2^(ℵ_ω) is a successor cardinal. That is, 2^(ℵ_ω) = κ⁺ for some cardinal κ ≥ ℵ_ω. So 2^(ℵ_ω) cannot be a limit cardinal, either singular or weakly inaccessible.

## How it follows from the hypothesis
1. **König's inequality for powers of 2** (`konig_two_pow`). For any infinite κ, cf(2^κ) > κ. Write c = 2^κ. Mathlib gives c < c^(cf c). If cf c ≤ κ, then c^(cf c) ≤ c^κ = 2^(κ·κ) = 2^κ = c, which is impossible. With κ = ℵ_ω this gives cf(2^(ℵ_ω)) > ℵ_ω. Cantor's theorem also gives ℵ_ω < 2^(ℵ_ω).
2. **Locating c on the aleph scale** (`succ_of_bounds`). Every cardinal c equals preAleph(o) for o = preAleph⁻¹(c). By the hypothesis, c < ℵ_{ω₁} = preAleph(ω + ω₁), so o < ω + ω₁.
3. **o is not 0.** Since ℵ₀ < c, we get ω = preAleph⁻¹(ℵ₀) < o.
4. **o is not a limit ordinal.** If it were, cf(c) = cf(c.ord) = cf(preOmega o) = cf(o) ≤ |o| ≤ |ω + ω₁| = ℵ₀ + ℵ₁ < ℵ_ω. That contradicts step 1. This is the only step that uses the hypothesis: it is what makes the index o countable-sized.
5. **So o is a successor.** Write o = γ + 1. Then c = preAleph(γ + 1) = (preAleph γ)⁺. Since ℵ_ω < c = κ⁺ with κ = preAleph γ, we get ℵ_ω ≤ κ.

## Why the hypothesis is needed
Mathlib only provides König's theorem, and that alone cannot rule out 2^(ℵ_ω) being a limit cardinal. König's theorem only says cf(2^(ℵ_ω)) > ℵ_ω. On its own, that still allows 2^(ℵ_ω) = ℵ_λ for a limit λ of large cofinality, or a weakly inaccessible value. The hypothesis puts 2^(ℵ_ω) below ℵ_{ω₁}. Then every limit cardinal in range has countable index, so its cofinality is at most ℵ₁, and König's bound excludes it. In ZFC alone, getting this conclusion needs Shelah's pcf bound 2^(ℵ_ω) < ℵ_{ω₄}, which Mathlib does not have.

```lean
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is a successor cardinal κ⁺ with κ ≥ ℵ_ω. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ κ : Cardinal.{0}, Cardinal.aleph.{0} Ordinal.omega0.{0} ≤ κ ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Order.succ κ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches the Lean statement. Both say: if ℵ_ω is a strong limit, then 2^(ℵ_ω) = κ⁺ for some κ ≥ ℵ_ω. The extra line "cannot be a limit cardinal, either singular or weakly inaccessible" just restates "is a successor cardinal".
- **Not from the wild part.** Result is already a theorem of ZFC, using Shelah's known pcf bound and nothing from the open conjecture. If ℵ_ω is a strong limit, then 2^(ℵ_ω) < ℵ_{ω₄}. The older bound 2^(ℵ_ω) < ℵ_{(2^ℵ₀)^+} also works.
  - Write 2^(ℵ_ω) = ℵ_λ with λ < ω₄. If λ were a limit ordinal, cf(2^(ℵ_ω)) = cf(λ) ≤ ℵ₃ < ℵ_ω, which contradicts König's theorem.
  - With the older bound, cf(λ) ≤ 2^ℵ₀ < ℵ_ω, since ℵ_ω is a strong limit. That gives the same contradiction.
  - This is exactly the proof given in the submission (steps 1–5), with ω₁ in place of ω₄. The cap at ω₁ adds nothing beyond "some index of cofinality below ℵ_ω". So the open hypothesis only stands in for a known theorem that Mathlib doesn't have. The write-up admits this itself: "In ZFC alone, getting this conclusion needs Shelah's pcf bound 2^(ℵ_ω) < ℵ_{ω₄}." That makes the conclusion a weakening of known mathematics, not a consequence of the wild hypothesis.
- **Novelty.** The ℵ_{ω₄} and ℵ_{(2^ℵ₀)^+} bounds are standard, and the step from them to "2^(ℵ_ω) is a successor cardinal" is the one-line König argument above. The search found the bounds and the open question; it did not find a source stating the successor-cardinal corollary itself.
- **Verdict:** not worth keeping.

Search: "Shelah aleph_omega strong limit 2^aleph_omega < aleph_omega_4 …"
- [Jech–Shelah, Possible pcf algebras](https://arxiv.org/pdf/math/9412208): states both bounds (ℵ_{(2^ℵ₀)^+} and ℵ_{ω₄}).
- [Power set at ℵ_ω: On a theorem of Woodin](https://arxiv.org/pdf/1601.04141): states the bound as min(ℵ_{(2^ℵ₀)^+}, ℵ_{ω₄}) and gives the consistency results.
- [Shelah, On what I do not understand, Part I](https://arxiv.org/pdf/math/9906113): lists "is 2^(ℵ_ω) < ℵ_{ω₁}?" as open.
- [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory): the source cited with the hypothesis.
