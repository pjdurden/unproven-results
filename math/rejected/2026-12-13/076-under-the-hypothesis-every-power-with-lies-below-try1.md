# Under the hypothesis, every power κ^μ with κ, μ ≤ ℵ_ω lies below ℵ_{ω₁}

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [076-under-the-hypothesis-every-power-with-lies-below-try1.lean](076-under-the-hypothesis-every-power-with-lies-below-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then κ^μ < ℵ_{ω₁} for all cardinals κ and μ with κ ≤ ℵ_ω and μ ≤ ℵ_ω. One case is ℵ_ω^ℵ₀ < ℵ_{ω₁}, which says there are fewer than ℵ_{ω₁} countable sequences of elements of ℵ_ω. This is the cardinal that pcf theory studies.

## How it follows from the hypothesis
Write A = ℵ_ω.
1. We have ℵ₀ ≤ A, and A < 2^A by Cantor's theorem. So κ ≤ A ≤ 2^A, and 2^A ≠ 0.
2. Raising both sides to the power μ keeps the order, so κ^μ ≤ (2^A)^μ.
3. The base 2^A is nonzero and μ ≤ A, so (2^A)^μ ≤ (2^A)^A.
4. (2^A)^A = 2^(A·A). Since A is infinite, A·A = A, so (2^A)^A = 2^A.
5. Steps 2 to 4 together give κ^μ ≤ 2^A. When A is a strong limit, the hypothesis gives 2^A < ℵ_{ω₁}, so κ^μ < ℵ_{ω₁}.

## Why the hypothesis is needed
Take κ = μ = ℵ_ω. Then ℵ_ω^ℵ_ω = 2^ℵ_ω, so the Result gives back the Hypothesis. The theorem `reverse` below proves this. The Result is therefore equivalent to Shelah's open ℵ_ω problem. It cannot be proved without the hypothesis unless that problem is settled.

```lean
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
NOTES:
- **Match.** The English claim states what Result says: assuming ℵ_ω is a strong limit, κ^μ < ℵ_{ω₁} for all κ, μ ≤ ℵ_ω. It claims nothing more.
- **Why FROM_WILD is NO.** Result is the Hypothesis restated. Standard cardinal arithmetic (ZFC alone) gives sup{κ^μ : κ, μ ≤ ℵ_ω} = ℵ_ω^ℵ_ω = 2^ℵ_ω. So "every such κ^μ < ℵ_{ω₁}" is just "2^ℵ_ω < ℵ_{ω₁}" in different words. The write-up admits this: its `reverse` theorem shows Result and Hypothesis are equivalent. The proof only uses the textbook bound κ^μ ≤ (2^A)^A = 2^A. The Hypothesis is used once and applied directly, not combined with anything. Nothing new about pcf theory or cardinal arithmetic comes out of it.
- **The highlighted case adds nothing.** The writeup singles out ℵ_ω^ℵ₀ < ℵ_{ω₁}. But for any strong limit singular κ, 2^κ = κ^cf(κ) is standard (Jech, ch. 5), so here ℵ_ω^ℵ₀ = 2^ℵ_ω. That case is the Hypothesis again, not a new consequence.
- **Novelty.** Both forms are well known. Shelah states the open problem as "ℵ_ω = ℶ_ω ⇒ 2^ℵ_ω < ℵ_{ω₁}". The proven bound is ℵ_{ω₄}, and the literature also states it for ℵ_ω^ℵ₀.
- **Verdict:** not worth keeping. It is a trivial reformulation of the open problem.
- **Search:** "strong limit singular cardinal 2^κ = κ^cf(κ) aleph_omega^aleph_0 Shelah bound aleph_omega_4". Sources:
  - [Shelah, Analytical Guide (arXiv math/9906022)](https://arxiv.org/pdf/math/9906022)
  - [FOM: Shelah talk](https://cs.nyu.edu/pipermail/fom/2000-August/004228.html)
  - [FOM: shelah](https://cs.nyu.edu/pipermail/fom/2000-August/004236.html)
  - [Leiden thesis (ℵ_ω^ℵ₀ < ℵ_{ω₄})](https://studenttheses.universiteitleiden.nl/access/item%3A3596944/view)
  - [Weak diamond and pcf theory](https://ar5iv.labs.arxiv.org/html/2405.03142)
  - [Rutgers cardinal arithmetic notes](https://sites.math.rutgers.edu/~fw173/Notes/cardinal%20arithmetic)
