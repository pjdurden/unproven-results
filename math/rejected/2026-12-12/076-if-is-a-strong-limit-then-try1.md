# If ℵ_ω is a strong limit, then ℵ_ω^ℵ₀ < ℵ_{ω₁}

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-then-try1.lean](076-if-is-a-strong-limit-then-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then the number of countable sequences of elements of a set of size ℵ_ω, which is the cardinal ℵ_ω^ℵ₀, is strictly less than ℵ_{ω₁}. Equivalently, ℵ_ω^ℵ₀ = ℵ_α for some countable ordinal α.

This is the form in which pcf theory usually states its bounds. Shelah's proven theorem gives ℵ_ω^ℵ₀ < ℵ_{ω₄}. The result here lowers that ceiling to ℵ_{ω₁} for countable powers of ℵ_ω, not just for 2^ℵ_ω.

## How it follows from the hypothesis
1. Let κ be any infinite cardinal. Cantor's theorem gives κ < 2^κ, so κ^ℵ₀ ≤ (2^κ)^ℵ₀.
2. Exponents multiply: (2^κ)^ℵ₀ = 2^(κ·ℵ₀).
3. Because κ is infinite, κ·ℵ₀ = κ. So 2^(κ·ℵ₀) = 2^κ, and therefore κ^ℵ₀ ≤ 2^κ.
4. Apply this to κ = ℵ_ω, which is infinite because ℵ₀ ≤ ℵ_α for every α. If ℵ_ω is a strong limit, the hypothesis gives 2^ℵ_ω < ℵ_{ω₁}. Combining this with step 3 gives ℵ_ω^ℵ₀ ≤ 2^ℵ_ω < ℵ_{ω₁}.

## Why the hypothesis is needed
When ℵ_ω is a strong limit, it has countable cofinality, and then 2^ℵ_ω = ℵ_ω^ℵ₀. The reason: 2^ℵ_ω is the product of the 2^ℵ_n over n, each factor is below ℵ_ω, so the product is at most ℵ_ω^ℵ₀. Step 3 gives the other inequality. So, under the strong-limit premise, the Result says the same thing as the open ℵ_ω problem, just stated for countable powers instead of the full power set. Proving it outright would settle Shelah's open question. ZFC alone gives only the ℵ_{ω₄} bound, which is a published theorem and is not available in Mathlib. Mathlib cannot bound ℵ_ω^ℵ₀ below ℵ_{ω₁} on its own: the hypothesis is the only source of the bound in the proof.

```lean
/-- If ℵ_ω is a strong limit cardinal, then the countable power ℵ_ω^ℵ₀
(the number of countable sequences from a set of size ℵ_ω) is below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    Cardinal.aleph.{0} Ordinal.omega0.{0} ^ Cardinal.aleph0.{0} <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The core English statement fits the Lean `Result`: if ℵ_ω is a strong limit, then ℵ_ω^ℵ₀ < ℵ_{ω₁}. The rewording "ℵ_ω^ℵ₀ = ℵ_α for some countable α" is also fine. Some of the surrounding prose oversells it. It says the result "lowers the ceiling to ℵ_{ω₁}… not just for 2^ℵ_ω". That is wrong on two counts: nothing was lowered without assuming the open hypothesis, and the countable-power version is not stronger than the 2^ℵ_ω version. That is a framing problem, not a mismatch between the English and the Lean, so MATCH is YES.
- **From wild: NO, because the Result restates the Hypothesis.** ℵ_ω^ℵ₀ ≤ 2^ℵ_ω always holds, so the proof only uses the hypothesis to bound the left side, which is trivial. Under the strong-limit premise the two are actually equal. ℵ_ω is then a singular strong limit of countable cofinality, and the classical Bukovský–Hechler result gives 2^κ = κ^cf(κ). The write-up admits this in its own "Why the hypothesis is needed" section. So Hypothesis and Result say the same thing in different notation, and the wild part does no work beyond being restated. The Result is also weaker than the Hypothesis in general.
- **Novelty: KNOWN.** The open problem is standard pcf theory: whether 2^ℵ_ω < ℵ_{ω₁} when ℵ_ω is a strong limit, given Shelah's proven ℵ_{ω₄} bound. The identity 2^κ = κ^cf(κ) for singular strong limits is textbook material (Jech, *Set Theory*, ch. 5). The search didn't find a page stating that identity next to this problem, but the identity itself is classical. Rewriting the problem in countable-power form adds nothing new.
- **Search:** "aleph_omega strong limit 2^aleph_omega = aleph_omega^aleph_0 bound aleph_{omega_4} Shelah open aleph_{omega_1}".
- **Verdict:** Not worth keeping. It is a trivial rewording of the hypothesis.

Sources:
- [arXiv 2503.18898 – Failure of Approachability at the Successor of the first Singular](https://arxiv.org/pdf/2503.18898)
- [Jech, expository proof of the ℵ_{ω₄} bound](https://personal.science.psu.edu/txj1/preprints/omega4.pdf)
- [arXiv 2405.03142 – Weak diamond and pcf theory](https://arxiv.org/pdf/2405.03142)
- [arXiv math/9412208 – Possible pcf algebras](https://arxiv.org/pdf/math/9412208)
- [Wikipedia – Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
