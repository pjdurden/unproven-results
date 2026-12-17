# Under the ℵ_ω hypothesis, only countably many cardinals lie below 2^(ℵ_ω)

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [076-under-the-hypothesis-only-countably-many-cardinals-lie-below-try1.lean](076-under-the-hypothesis-only-countably-many-cardinals-lie-below-try1.lean)

## Result
If ℵ_ω is a strong limit cardinal, then the set of all cardinals strictly below 2^(ℵ_ω) is countable. This set contains every finite cardinal and every infinite cardinal in that range. Equivalently, only countably many infinite cardinals lie between ℵ_ω and its power set.

## How it follows from the hypothesis
1. Assume ℵ_ω is a strong limit. The hypothesis gives c := 2^(ℵ_ω) < ℵ_{ω₁}.
2. c is infinite, because ℵ₀ ≤ ℵ_ω < 2^(ℵ_ω) by Cantor's theorem.
3. Every infinite cardinal is an aleph, so c = ℵ_α for some ordinal α (lemma `exists_aleph_eq`).
4. The aleph function is strictly monotone, so ℵ_α < ℵ_{ω₁} gives α < ω₁ (lemma `aleph_lt_iff`).
5. Since α < ω₁ = ord(ℵ₁), card(α) < ℵ₁, which means card(α) ≤ ℵ₀. So α is a countable ordinal.
6. A countable ordinal has only countably many ordinals below it (lemma `countable_Iio_of_card_le`, using #(Iio α) = card α).
7. Every cardinal d < ℵ_α is of one of two kinds. If it is finite, it is some natural number n. If it is infinite, it equals ℵ_β for some β, and β < α by step 4's monotonicity. So Iio(ℵ_α) is contained in (range of ℕ) ∪ aleph''(Iio α).
8. Both pieces are countable. Their union is countable, so Iio(2^(ℵ_ω)) is countable.

## Why the hypothesis is needed
ZFC says nothing on its own about how many cardinals lie below 2^(ℵ_ω). Without extra assumptions, 2^(ℵ_ω) could be as large as ℵ_{ω₁+1} or larger, and then uncountably many cardinals (ℵ_β for every β < ω₁) would lie below it. The best bound known in ZFC is Shelah's 2^(ℵ_ω) < ℵ_{ω₄}. That bound still leaves room for ℵ₃ many cardinals below 2^(ℵ_ω), so it does not give countability. The hypothesis supplies exactly the ω₁ cap. That cap is what makes the aleph index of 2^(ℵ_ω) a countable ordinal, and this is what keeps the set of smaller cardinals countable. Mathlib has no pcf theory, so none of this can be reached without the assumption.

```lean
/-- If ℵ_ω is a strong limit cardinal, only countably many cardinals lie below 2^(ℵ_ω). -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Set.Iio ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0})).Countable
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English headline matches `Result`: if ℵ_ω is a strong limit, then `Set.Iio (2^ℵ_ω)` in `Cardinal.{0}` is countable. The added sentence ("equivalently, only countably many infinite cardinals lie between ℵ_ω and 2^ℵ_ω") is also true, because ℕ and the alephs up to ℵ_ω are countable. So the English claims nothing beyond the Lean statement.
- **FROM_WILD ,  NO. The Result restates the hypothesis.** For any infinite cardinal c = ℵ_α, the set Iio(c) is countable exactly when α < ω₁, which is exactly when c < ℵ_{ω₁}.
  - One direction is the submitted proof (steps 3–8).
  - The other direction is standard. If c ≥ ℵ_{ω₁}, then ℵ_β lies below c for every β < ω₁, and that gives uncountably many cardinals below c.
  - So under the shared strong-limit premise, `Result` and `Hypothesis` are equivalent in ZFC. "Only countably many cardinals lie below 2^ℵ_ω" is just "2^ℵ_ω < ℵ_{ω₁}" rewritten with the definition of ω₁ = the first uncountable ordinal. The proof only translates "index < ω₁" into "index is countable". It adds no mathematical content.
  - The "Why the hypothesis is needed" section is accurate. It actually confirms the point: the hypothesis supplies exactly the ω₁ cap, and the Result is that cap stated another way.
- **NOVELTY ,  KNOWN.** This is a trivial reformulation of Shelah's open ℵ_ω problem, which is itself well documented:
  - Shelah's ZFC bound is 2^ℵ_ω < min(ℵ_{(2^ℵ₀)⁺}, ℵ_{ω₄}).
  - "Is 2^ℵ_ω < ℵ_{ω₁}?" appears as an open problem in Gitik's problem list and in Jech/Shelah.
  - The countable-index formulation is folklore.
- **Searches:** one query, "Shelah aleph_omega strong limit 2^aleph_omega < aleph_omega_1 open problem pcf". Sources:
  - [Possible pcf algebras (Jech–Shelah), arXiv math/9412208](https://arxiv.org/pdf/math/9412208)
  - [Cardinal arithmetic and Woodin cardinals, arXiv math/0203081](https://arxiv.org/pdf/math/0203081)
  - [Shelah, "On what I do not understand", arXiv math/9906113](https://ar5iv.labs.arxiv.org/html/math/9906113)
  - [Weak diamond and pcf theory, arXiv 2405.03142](https://arxiv.org/pdf/2405.03142)
  - [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
- **Verdict:** not worth keeping. It is the hypothesis rewritten, not a consequence of it.
