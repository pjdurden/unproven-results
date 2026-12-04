# If ℵ_ω is a strong limit, 2^(ℵ_ω) is a successor cardinal ℵ_{β+1} with ω ≤ β < ω₁

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-2-is-a-successor-cardinal-1-with-try2.lean](076-if-is-a-strong-limit-2-is-a-successor-cardinal-1-with-try2.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then the power set of ℵ_ω has the size of a successor cardinal with a countable index: there is an ordinal β with ω ≤ β < ω₁ and 2^(ℵ_ω) = (ℵ_β)⁺ = ℵ_{β+1}. So 2^(ℵ_ω) is never a limit cardinal, and it is the successor of some ℵ_β with β countable and β ≥ ω.

## How it follows from the hypothesis
1. König's inequality. Let A = ℵ_ω and κ = 2^A. Then A < cf(κ). Suppose instead cf(κ) ≤ A. Mathlib gives κ < κ^cf(κ). We also have κ^cf(κ) ≤ κ^A = 2^(A·A) = 2^A = κ, which is a contradiction.
2. Cantor gives ℵ₀ ≤ A < κ. So κ is infinite, and κ = ℵ_α for some ordinal α.
3. The hypothesis gives ℵ_α = κ < ℵ_{ω₁}. So α < ω₁, which means card α ≤ ℵ₀.
4. Split into cases on α: zero, successor, or limit.
   - α = 0 would give κ = ℵ₀ ≤ A < κ. That is impossible.
   - If α is a limit, then cf(κ) = cf(ω_α) = cf(α) ≤ card α ≤ ℵ₀ ≤ A. This contradicts step 1.
   - So α = β+1. Then β < α < ω₁, and κ = ℵ_{β+1} = (ℵ_β)⁺ (lemma `aleph_succ'`).
5. From A < (ℵ_β)⁺ we get ℵ_ω ≤ ℵ_β, so ω ≤ β.

Reverse direction: if 2^(ℵ_ω) = ℵ_{β+1} with β < ω₁, then card(β+1) = card β + 1 ≤ ℵ₀. So β+1 < ω₁, and 2^(ℵ_ω) < ℵ_{ω₁}. The Result is therefore equivalent to the Hypothesis.

## Why the hypothesis is needed
ZFC together with König's theorem only says that 2^(ℵ_ω) has cofinality above ℵ_ω. On its own that does not rule out a value such as ℵ_{ω₁+1}. The countable bound on the index β is exactly what the open ℵ_ω problem provides. Because `reverse` proves that the Result implies the Hypothesis, proving the Result outright would settle Shelah's open problem. Going from "below ℵ_{ω₁}" to "a successor with countable index" is not just a relabelling. It needs König's inequality together with the fact that a limit aleph with countable index has countable cofinality.

```lean
/-- If ℵ_ω is a strong limit, then 2^(ℵ_ω) is the successor cardinal of ℵ_β
for some ordinal β with ω ≤ β < ω₁. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ β : Ordinal.{0}, Ordinal.omega0.{0} ≤ β ∧ β < (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) =
        Order.succ (Cardinal.aleph.{0} β)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim and the Lean `Result` say the same thing. If ℵ_ω is a strong limit, then 2^(ℵ_ω) = succ(ℵ_β) for some β with ω ≤ β < ω₁. `Order.succ` on `Cardinal` is the successor cardinal, so ℵ_β⁺ = ℵ_{β+1}. The quantifiers, bounds and conditional form line up, and the English claims nothing extra.
- **FROM_WILD.** The Result is a reformulation of the Hypothesis, not something that follows from it. The write-up itself proves the reverse direction, so Result ⇔ Hypothesis in ZFC. The extra step uses only standard facts:
  - König: cf(2^(ℵ_ω)) > ℵ_ω.
  - A limit aleph ℵ_α with α < ω₁ has countable cofinality, so 2^(ℵ_ω) can't be one.
  - The lower bound β ≥ ω comes from Cantor.
  
  Nothing beyond the hypothesis's own content is used. Proving this Result is exactly as hard as Shelah's open problem, and the "successor with countable index" form follows at once from the ceiling. This is the "restatement" case, so the answer is NO.
- **NOVELTY.** The underlying problem is well documented. Shelah proved the bound ℵ_{ω₄}, Jech–Shelah also give 2^(ℵ_ω) < ℵ_{(2^ℵ₀)⁺}, and whether 2^(ℵ_ω) can exceed ℵ_{ω₁} is still open. I didn't find the exact "successor with countable index" wording. It doesn't need a citation, though: it's a routine consequence of König that anyone in the field would see immediately. So it isn't new.
- **Verdict:** not worth keeping. It's a near-trivial equivalent form of the open hypothesis, and nothing new comes out of it.
- **Searches:** one query: "aleph_omega strong limit 2^aleph_omega < aleph_omega_1 Shelah open problem successor cardinal countable index". Sources:
  - [Possible pcf algebras (Jech–Shelah)](https://arxiv.org/pdf/math/9412208)
  - [The power set function](https://arxiv.org/pdf/math/0212405)
  - [Collection of Shelah abstracts](https://arxiv.org/pdf/2209.01617)
  - [arXiv 1812.05291](https://arxiv.org/pdf/1812.05291)
  - [Pcf theory, Wikipedia](https://en.wikipedia.org/wiki/Pcf_theory)
