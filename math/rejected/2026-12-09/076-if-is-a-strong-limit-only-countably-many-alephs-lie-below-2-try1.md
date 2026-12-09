# If ℵ_ω is a strong limit, only countably many alephs lie below 2^(ℵ_ω)

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-only-countably-many-alephs-lie-below-2-try1.lean](076-if-is-a-strong-limit-only-countably-many-alephs-lie-below-2-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then the set of ordinals α with ℵ_α ≤ 2^(ℵ_ω) is countable. Put another way, only countably many infinite cardinals lie between ℵ_0 and 2^(ℵ_ω).

Without the hypothesis, this set could be as large as the full index of 2^(ℵ_ω). Shelah's ℵ_{ω₄} bound, for example, still allows uncountably many indices (all α < ω₄).

## How it follows from the hypothesis
1. Assume ℵ_ω is a strong limit. The hypothesis then gives 2^(ℵ_ω) < ℵ_{ω₁}.
2. By Cantor, 2^(ℵ_ω) > ℵ_ω ≥ ℵ_0, so 2^(ℵ_ω) is infinite. Every infinite cardinal is an aleph, so ℵ_β = 2^(ℵ_ω) for some ordinal β (helper `exists_aleph_wild`).
3. ℵ_β < ℵ_{ω₁} and aleph is strictly monotone, so β < ω₁.
4. From β < ω₁ = (ℵ_1).ord we get card β < ℵ_1 = succ ℵ_0, so card β ≤ ℵ_0. The set of ordinals below β has cardinality lift(card β), so it is countable.
5. Take any α with ℵ_α ≤ 2^(ℵ_ω) = ℵ_β. By monotonicity α ≤ β, so the whole set lies inside Iio β ∪ {β}, which is countable.

Converse (`reverse`): suppose the set is countable but ℵ_{ω₁} ≤ 2^(ℵ_ω). Then every α < ω₁ satisfies ℵ_α ≤ 2^(ℵ_ω), so Iio ω₁ is a subset of the set and must be countable. But #(Iio ω₁) = lift ℵ_1, which would force ℵ_1 ≤ ℵ_0. That is false.

## Why the hypothesis is needed
The `reverse` theorem shows that Result is equivalent to Hypothesis, so proving Result outright would settle Shelah's open problem. The proof also needs two separate facts:
- 2^(ℵ_ω) is itself an aleph with a countable index (steps 2 to 4).
- The ordinals below a countable ordinal form a countable set, which comes from the cardinality of `Iio`.

```lean
/-- If ℵ_ω is a strong limit, then only countably many ordinals α satisfy ℵ_α ≤ 2^(ℵ_ω),
i.e. there are only countably many infinite cardinals up to 2^(ℵ_ω). -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    {α : Ordinal.{0} |
      Cardinal.aleph.{0} α ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0}}.Countable
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as Result: if ℵ_ω is a strong limit, then {α : ℵ_α ≤ 2^(ℵ_ω)} is countable. The headline says "below" where Lean has ≤, but that doesn't change whether the set is countable, so it's harmless. The "without the hypothesis" remark about the ℵ_{ω₄} bound is commentary, not part of the claim.
- **FROM_WILD = NO. This is a restatement of the hypothesis.** The write-up proves this itself in its `reverse` theorem: Result ⇔ Hypothesis. Once you fix the strong-limit assumption, "only countably many alephs up to 2^(ℵ_ω)" just means "the aleph index of 2^(ℵ_ω) is a countable ordinal," which means 2^(ℵ_ω) < ℵ_{ω₁}. The proof only re-indexes: 2^(ℵ_ω) = ℵ_β with β < ω₁, and Iio β is countable. Basic cardinal facts handle all of that. It says nothing new about cardinal arithmetic at ℵ_ω. It reaches no new mathematical consequence, adds no new strength and uses no new idea. Its own "Why the hypothesis is needed" section admits that proving Result would just *be* solving Shelah's problem. It's not worth keeping.
- **NOVELTY: KNOWN.** As an equivalent form of the open problem, it adds nothing new. The problem itself (whether a strong limit ℵ_ω forces 2^(ℵ_ω) < ℵ_{ω₁}) is the standard open pcf question. The known bounds are ℵ_{ω₄} and ℵ_{(2^ℵ₀)^+}, and the literature notes that 2^(ℵ_ω) = max pcf{ℵ_n}. I ran one search, and no source treated the "countably many alephs" wording as a separate result. That's expected, since it's a one-line rephrasing. The search returned mostly older papers, so I didn't check for very recent work.
- Search: "Shelah 2^aleph_omega < aleph_omega_1 open problem strong limit pcf".

Sources:
- [Jech–Shelah, Possible pcf algebras](https://arxiv.org/pdf/math/9412208)
- [Shelah, Analytical Guide and updates for "Cardinal Arithmetic"](https://arxiv.org/pdf/math/9906022)
- [Shelah, PCF Theory](https://arxiv.org/pdf/math/0501308)
- [Cardinal characteristics at aleph omega](https://ar5iv.arxiv.org/html/1812.05291)
- [Jech, singular cardinals preprint](https://personal.science.psu.edu/txj1/preprints/singular.pdf)
- [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
