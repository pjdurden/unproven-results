# If ℵ_ω is a strong limit, only countably many cardinals lie below 2^(ℵ_ω)

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-only-countably-many-cardinals-lie-below-try1.lean](076-if-is-a-strong-limit-only-countably-many-cardinals-lie-below-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then the set of all cardinals strictly below 2^(ℵ_ω), finite and infinite, is countable. Equivalently, the continuum function at ℵ_ω only goes up a countable number of cardinal steps.

## How it follows from the hypothesis
1. The hypothesis gives κ := 2^(ℵ_ω) < ℵ_{ω₁}, where ω₁ = (ℵ_1).ord.
2. Mathlib's `preAleph : Ordinal ≃o Cardinal` lists all cardinals, finite ones included, in increasing order. It satisfies ℵ_o = preAleph(ω + o). Applying the inverse order isomorphism to step 1 gives p := preAleph⁻¹(κ) < ω + ω₁.
3. ω₁ absorbs ω on the left: ω + ω₁ = ω₁. This holds because ω·ω has cardinality ℵ₀ < ℵ₁, so ω·ω ≤ ω₁, and a + b = b exactly when a·ω ≤ b. So p < ω₁ = (ℵ₁).ord.
4. By `lt_ord`, card p < ℵ₁ = succ ℵ₀, so card p ≤ ℵ₀.
5. So the set of ordinals below p is countable, because its cardinality is the lift of card p.
6. The map c ↦ preAleph⁻¹(c) preserves order, so every cardinal c < κ is preAleph of some ordinal below p. The set Iio κ is therefore contained in the image of a countable set, which makes it countable.

## Why the hypothesis is needed
In ZFC, if ℵ_ω is a strong limit then 2^(ℵ_ω) = ℵ_α for some α. The cardinals below 2^(ℵ_ω) are the natural numbers together with the ℵ_β for β < α. That set is countable exactly when α is a countable ordinal, which is exactly when 2^(ℵ_ω) < ℵ_{ω₁}.

So the Result is equivalent to Shelah's open problem. If 2^(ℵ_ω) ≥ ℵ_{ω₁}, the cardinals ℵ_β for β < ω₁ are all distinct and all below 2^(ℵ_ω), which gives uncountably many. Shelah's ZFC bound 2^(ℵ_ω) < ℵ_{ω₄} only shows that this set has size less than ℵ₄, not that it is countable. Because the Result is as strong as the hypothesis, it cannot be proved outright without settling the open problem.

```lean
/-- If ℵ_ω is a strong limit cardinal, then only countably many cardinals
(finite or infinite) lie strictly below 2^(ℵ_ω). -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Set.Iio ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0})).Countable
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim matches the Lean `Result` and asserts nothing extra. Under the strong-limit assumption on ℵ_ω, it says `Set.Iio (2^ℵ_ω)` is countable, with finite cardinals included. The "countably many cardinal steps" wording and the equivalence argument are both correct ZFC observations.
- **FROM_WILD:** NO, because the Result is just the hypothesis said another way. Every infinite cardinal is ℵ_α for some α. So "only countably many cardinals lie below 2^ℵ_ω" means 2^ℵ_ω = ℵ_α with α < ω₁, which is the same as 2^ℵ_ω < ℵ_{ω₁}. The write-up admits this itself ("the Result is equivalent to Shelah's open problem"). The proof only translates the hypothesis through `preAleph` and the fact ω + ω₁ = ω₁. It adds no new mathematics and has no independent content, so it isn't worth keeping.
- **NOVELTY:** The open problem is well documented. Shelah asks it in his 1999 notes ("Assume ℵ_ω is strong limit. Is 2^ℵ_ω < ℵ_{ω₁}?"), and Jech–Shelah state the ZFC bound 2^ℵ_ω < ℵ_{ω₄}. The countable-index form is the standard way to state it: the ℵ-index of 2^ℵ_ω is a countable ordinal. I found no paper that writes the Result's exact "Iio is countable" phrasing, but it is trivially the same statement, so it counts as KNOWN.
- **Searches:** "Shelah aleph_omega strong limit 2^aleph_omega < aleph_omega_1 open problem pcf". The sources I found date from 1992 to 2018, so I didn't confirm the problem is still open today. That doesn't change the verdict, because the Result is equivalent to the hypothesis either way.

Sources:
- [Shelah, arXiv math/9906113 (open problems; "Is 2^ℵω < ℵω1?")](https://arxiv.org/pdf/math/9906113)
- [Jech–Shelah, Possible pcf algebras, arXiv math/9412208](https://arxiv.org/pdf/math/9412208)
- [On a Conjecture of Tarski on Products of Cardinals, arXiv math/9201247](https://ar5iv.labs.arxiv.org/html/math/9201247)
- [arXiv 1812.05291 (Garti–Gitik–Shelah, characteristics at strong limit singulars)](https://arxiv.org/pdf/1812.05291)
- [arXiv math/9201251](https://arxiv.org/pdf/math/9201251)
- [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
