# Under the ℵ_ω hypothesis, ℵ_ω^ℵ₀ and ℵ_ω^ℵ_ω are both below ℵ_{ω₁}

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [076-under-the-hypothesis-and-are-both-below-try1.lean](076-under-the-hypothesis-and-are-both-below-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then two counts stay below ℵ_{ω₁}:
- the number of countable sequences of elements of ℵ_ω, which is ℵ_ω^ℵ₀;
- the number of functions from ℵ_ω to itself, which is ℵ_ω^ℵ_ω.

## How it follows from the hypothesis
1. Take infinite cardinals with ℵ₀ ≤ a and 0 < b ≤ a. Cantor's theorem gives a < 2^a. Raising both sides to the power b gives a^b ≤ (2^a)^b.
2. By the exponent law, (2^a)^b = 2^(a·b).
3. Since a is infinite and 0 < b ≤ a, we have a·b = a. So a^b ≤ 2^a. This is the lemma `pow_le_two_pow`.
4. Set a = ℵ_ω, first with b = ℵ₀ and then with b = ℵ_ω. This gives ℵ_ω^ℵ₀ ≤ 2^ℵ_ω and ℵ_ω^ℵ_ω ≤ 2^ℵ_ω.
5. The hypothesis, applied to the strong limit assumption, gives 2^ℵ_ω < ℵ_{ω₁}. Combining this with step 4 gives both bounds.

## Why the hypothesis is needed
ZFC alone does not bound either count below ℵ_{ω₁}. When ℵ_ω is a strong limit, its cofinality is ω, and in that case ℵ_ω^ℵ_ω = 2^ℵ_ω and ℵ_ω^ℵ₀ = 2^ℵ_ω. So the second bound is exactly the hypothesis written in terms of self-maps, and the first carries the same content for countable sequences. Without the hypothesis, the best proven bound is Shelah's ℵ_{ω₄}. Nothing in Mathlib rules out ℵ_ω^ℵ₀ ≥ ℵ_{ω₁} for a strong limit ℵ_ω, so the content comes from the wild claim.

```lean
/-- If ℵ_ω is a strong limit, then both the number of countable sequences in ℵ_ω
and the number of self-maps of ℵ_ω are smaller than ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ Cardinal.aleph0.{0} <
        Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord ∧
      (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
        Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English description matches Result exactly. It covers the same strong-limit assumption and the same two strict bounds below ℵ_{ω₁}, and claims nothing more. However, Result adds nothing to the Hypothesis. It is the Hypothesis written in two different forms.

- **Self-maps are just the hypothesis restated.** In ZFC, ℵ_ω^ℵ_ω = 2^ℵ_ω always holds, with no strong-limit assumption needed: 2^κ ≤ κ^κ ≤ (2^κ)^κ = 2^κ. So the second conjunct is the Hypothesis word for word.
- **Countable sequences are equivalent too.** If ℵ_ω is a strong limit, it is singular with cofinality ω, so κ^cf κ = 2^κ gives ℵ_ω^ℵ₀ = 2^ℵ_ω. Shelah states this outright in [arXiv math/9201251](https://ar5iv.arxiv.org/html/math/9201251). So the first conjunct is also just the Hypothesis.
- **The proof only weakens.** It uses a^b ≤ 2^a for b ≤ a, then applies the Hypothesis. That only gives "≤ the hypothesis bound", which is a trivial step.
- **The proof's own text admits it.** Its "Why the hypothesis is needed" section says "the second bound is exactly the hypothesis written in terms of self-maps." That is the definition of a restatement.
- **Already in the literature.** Shelah's known ℵ_{ω₄} bound is routinely stated both as 2^ℵ_ω < ℵ_{ω₄} and as ℵ_ω^ℵ₀ < ℵ_{ω₄}. Swapping ω₄ for ω₁ in that standard pair gives Result. Whether ℵ_ω can be a strong limit with 2^ℵ_ω > ℵ_{ω₁} is listed as open.

Verdict: discard. This is a tautological reformulation of the open problem, not a consequence of it.

Sources:
- [Shelah, arXiv math/9201251](https://ar5iv.arxiv.org/html/math/9201251)
- [Golshani, "Shelah's bounds at ℵ_ω", arXiv 2612.14263](https://arxiv.org/pdf/2612.14263)
- [Power set at ℵ_ω: On a theorem of Woodin, arXiv 1601.04141](https://arxiv.org/pdf/1601.04141)
- [FOM: Shelah talk](https://cs.nyu.edu/pipermail/fom/2000-August/004228.html)
