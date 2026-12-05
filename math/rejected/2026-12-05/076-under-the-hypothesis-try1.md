# Under the hypothesis, ℵ_ω^ℵ₁ < ℵ_{ω₁}

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [076-under-the-hypothesis-try1.lean](076-under-the-hypothesis-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then there are fewer than ℵ_{ω₁} sequences of length ω₁ made from ordinals below ℵ_ω. In symbols: ℵ_ω^ℵ₁ < ℵ_{ω₁}.

This is a statement about cardinal exponentiation with an uncountable exponent. The hypothesis itself only talks about 2^ℵ_ω.

## How it follows from the hypothesis
1. Assume ℵ_ω is a strong limit. The hypothesis then gives 2^ℵ_ω < ℵ_{ω₁}.
2. By Cantor's theorem, ℵ_ω < 2^ℵ_ω. Raising both sides to the power ℵ₁ (exponentiation is monotone in the base) gives ℵ_ω^ℵ₁ ≤ (2^ℵ_ω)^ℵ₁.
3. By the law of exponents, (2^ℵ_ω)^ℵ₁ = 2^(ℵ_ω · ℵ₁).
4. Both factors are infinite, so the product equals the larger one: ℵ_ω · ℵ₁ = max(ℵ_ω, ℵ₁). Since 1 ≤ ω, we have ℵ₁ ≤ ℵ_ω, so the product is ℵ_ω.
5. Putting steps 2 to 4 together gives ℵ_ω^ℵ₁ ≤ 2^ℵ_ω. Step 1 then gives ℵ_ω^ℵ₁ < ℵ_{ω₁}.

## Why the hypothesis is needed
ZFC places no countable bound on ℵ_ω^ℵ₁. Assume ℵ_ω is a strong limit. Then 2^ℵ_ω equals the product of the 2^ℵ_n, which is at most ℵ_ω^ℵ₀. That in turn is at most ℵ_ω^ℵ₁, which is at most 2^ℵ_ω by step 5. So ℵ_ω^ℵ₁ = 2^ℵ_ω, and the Result is equivalent to the open ℵ_ω problem itself. A proof of the Result without the hypothesis would therefore settle Shelah's open problem. The best known ZFC bound is ℵ_{ω₄}, and it says nothing below ℵ_{ω₁}. Only the cap from the hypothesis makes the strict inequality hold.

```lean
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    Cardinal.aleph.{0} Ordinal.omega0.{0} ^ Cardinal.aleph.{0} 1 <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is the hypothesis stated in a different form, with no new content.

- **Match.** The Lean statement and the English say the same thing. `(aleph 1).ord` is ω₁, so `aleph ((aleph 1).ord)` is ℵ_{ω₁}. Under the assumption that ℵ_ω is a strong limit, the Result says ℵ_ω^ℵ₁ < ℵ_{ω₁}. The English reading of ℵ_ω^ℵ₁ as the number of ω₁-sequences of ordinals below ℵ_ω is correct.
- **Not from the wild part.** The submission's own "Why the hypothesis is needed" section gives this away. If ℵ_ω is a strong limit, a textbook fact (Bukovský/Hechler; Jech, *Set Theory*, Ch. 5) gives 2^ℵ_ω = ℵ_ω^cf(ℵ_ω) = ℵ_ω^ℵ₀. Then ℵ_ω^ℵ₀ ≤ ℵ_ω^ℵ₁ ≤ 2^(ℵ_ω·ℵ₁) = 2^ℵ_ω, so ℵ_ω^ℵ₁ = 2^ℵ_ω. That makes the Result provably equivalent to the Hypothesis in ZFC. The derivation applies the hypothesis once and adds only Cantor's theorem, the exponent laws and ℵ_ω·ℵ₁ = ℵ_ω. That is exactly the "restatement" case the rubric says to reject.
- **Known.** The search found the standard facts and no separate statement of this Result. Shelah's pcf bound says that if ℵ_ω is a strong limit then 2^ℵ_ω < ℵ_{ω₄}, and the FOM archive also has it in the form ℵ_ω^ℵ₀ ≤ 2^ℵ₀ + ℵ_{ω₄}. Whether the subscript ω₄ can be lowered to ω₁ is the known open problem. Writing the same quantity as ℵ_ω^ℵ₁ instead of 2^ℵ_ω is a standard identity, so the Result adds nothing.
- **Search used:** "strong limit singular cardinal 2^kappa = kappa^cf(kappa) aleph_omega^aleph_0 < aleph_omega_4 Shelah".

Sources:
- [Jech, "On the cofinality of countable products of cardinal numbers" / ω₄ bound exposition](https://personal.science.psu.edu/txj1/preprints/omega4.pdf)
- [FOM: shelah (2000)](https://cs.nyu.edu/pipermail/fom/2000-August/004236.html)
- [Possible pcf algebras, arXiv math/9412208](https://arxiv.org/pdf/math/9412208)
- [The power set function, arXiv math/0212405](https://arxiv.org/pdf/math/0212405)
- [Pcf theory, Wikipedia](https://en.wikipedia.org/wiki/Pcf_theory)
