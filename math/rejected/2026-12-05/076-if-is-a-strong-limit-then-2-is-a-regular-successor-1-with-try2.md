# If ℵ_ω is a strong limit, then 2^(ℵ_ω) is a regular successor ℵ_{β+1} with ω ≤ β < ω₁

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-then-2-is-a-regular-successor-1-with-try2.lean](076-if-is-a-strong-limit-then-2-is-a-regular-successor-1-with-try2.lean)

## Result
Assume ℵ_ω is a strong limit cardinal. Then there is a countable ordinal β with ω ≤ β < ω₁ such that 2^(ℵ_ω) = ℵ_{β+1}. Also, 2^(ℵ_ω) is a regular cardinal: the cofinality of its initial ordinal equals 2^(ℵ_ω).

So 2^(ℵ_ω) cannot be a limit cardinal, and its index cannot be uncountable. It is exactly the successor of some ℵ_β with β countable. The converse also holds, as `reverse` below shows.

## How it follows from the hypothesis
1. Write κ = ℵ_ω and c = 2^κ. By Cantor's theorem κ < c. So c is infinite, and c = ℵ_α for some ordinal α.
2. The hypothesis gives c < ℵ_{ω₁}. Aleph is strictly monotone, so α < ω₁ and α is countable.
3. König-type bound: κ < cf(c). Suppose instead cf(c) ≤ κ. Then by König, c < c^cf(c) ≤ c^κ = (2^κ)^κ = 2^(κ·κ) = 2^κ = c. This is a contradiction.
4. Split into cases on α. If α = 0, then c = ℵ₀ < κ, which contradicts step 1.
5. If α is a limit ordinal, then cf(ℵ_α) = cf(ω_α) = cf(α). Since α < ω₁, cf(α) = ℵ₀ ≤ κ, which contradicts step 3.
6. So α = β + 1 and β < α < ω₁. From κ < c we get ℵ_ω < ℵ_{β+1}. So ω < β + 1, which gives ω ≤ β.
7. Regularity: cf(ω_{β+1}) = ℵ_{β+1}, so cf(c) = c.
8. Converse: suppose c = ℵ_{β+1} with β < ω₁. Then β + 1 is still countable, so β + 1 < ω₁ and c < ℵ_{ω₁}.

## Why the hypothesis is needed
Without the hypothesis, the argument above only gives König's inequality about where 2^(ℵ_ω) falls among the alephs. That inequality does not rule out a limit cardinal ℵ_α of uncountable cofinality, such as ℵ₁, ℵ₂ or ℵ₃. It also does not rule out an uncountable index. Both cases are excluded only because α is countable, and that is exactly what the bound 2^(ℵ_ω) < ℵ_{ω₁} gives. Steps 2 and 5 depend on it. Step 8 shows the Result is equivalent to the hypothesis, so proving the Result outright would settle Shelah's open problem.

```lean
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ β : Ordinal.{0}, β < (Cardinal.aleph.{0} 1).ord ∧ Ordinal.omega0 ≤ β ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) = Cardinal.aleph.{0} (β + 1) ∧
      ((2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})).ord.cof =
        (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0})
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says the same thing as the Lean Result. Both say that if ℵ_ω is a strong limit, there is some β with ω ≤ β < ω₁ such that 2^(ℵ_ω) = ℵ_{β+1}, and 2^(ℵ_ω) is regular (cof of its `.ord` = itself). The English adds that the converse holds. That is a side remark, not a claim made inside Result, so it doesn't break the match.
- **From the wild part: no.** The Result is the hypothesis restated together with standard ZFC facts, and the write-up admits this in step 8. Everything beyond the bare inequality is textbook:
  - König's theorem gives cf(2^κ) > κ.
  - 2^(ℵ_ω) > ℵ_ω, so it is ℵ_α with α ≥ ω+1.
  - A limit aleph ℵ_α with α countable has cofinality cf(α) = ℵ₀.
  - Successor alephs are regular (this uses choice, which Mathlib has).

  So "2^(ℵ_ω) < ℵ_{ω₁}" and "2^(ℵ_ω) = ℵ_{β+1} for some countable β ≥ ω, and it is regular" are the same statement once those facts are added. The hypothesis does all the work and nothing new comes out of it. This is the restatement case named in the criteria.
- **Novelty.** Search: "aleph_omega strong limit 2^aleph_omega < aleph_omega_1 regular cardinal successor cofinality König Shelah open problem".
  - The literature states the open problem and Shelah's proven bound min(ℵ_{(2^ℵ₀)⁺}, ℵ_{ω₄}) ([Jech–Shelah, Possible pcf algebras](https://arxiv.org/pdf/math/9412208); [Power set at ℵ_ω: On a theorem of Woodin](https://arxiv.org/pdf/1601.04141)).
  - Known consistency results build models where 2^(ℵ_ω) = ℵ_{ω+α+1} for countable α, so they already have exactly this "countable successor" form ([1601.04141](https://arxiv.org/pdf/1601.04141)).
  - [Shelah, The power set function](https://arxiv.org/pdf/math/0212405) also discusses the ℵ_{ω₁} bound.
  - Turning "< ℵ_{ω₁}" into "a countable successor index" is a standard König/cofinality exercise. I found no source that states it as a separate result, but it isn't new mathematics.
- **Verdict:** not worth keeping. It is a correct but trivial equivalent reformulation of the open problem.
