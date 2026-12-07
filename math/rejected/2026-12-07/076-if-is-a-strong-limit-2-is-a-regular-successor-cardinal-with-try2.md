# If ℵ_ω is a strong limit, 2^(ℵ_ω) is a regular successor cardinal with only countably many cardinals below it

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-2-is-a-regular-successor-cardinal-with-try2.lean](076-if-is-a-strong-limit-2-is-a-regular-successor-cardinal-with-try2.lean)

## Result
Assume ℵ_ω is a strong limit cardinal. Then:

1. Only countably many cardinals lie below 2^(ℵ_ω).
2. 2^(ℵ_ω) = λ⁺ for some cardinal λ ≥ ℵ_ω, and λ⁺ is a regular cardinal.

So 2^(ℵ_ω) cannot be a limit cardinal. It cannot be ℵ_{ω+ω}, ℵ_{ω·2+ω}, or any other ℵ_γ whose index γ is a limit ordinal.

## How it follows from the hypothesis
1. Let P = 2^(ℵ_ω). Cantor's theorem gives ℵ_ω < P. So P is infinite, and P = ℵ_δ for some ordinal δ.
2. The hypothesis says ℵ_δ < ℵ_{ω₁}, so δ < ω₁. Then |δ| ≤ ℵ₀, which means the set of ordinals below δ is countable.
3. A cardinal κ < ℵ_δ is either a natural number or ℵ_β for some β < δ. So the cardinals below P sit inside ℕ ∪ {ℵ_β : β < δ}, and that set is countable. This proves part (1).
4. Split into cases on δ.
   - δ = 0 is impossible, since then P = ℵ₀ < ℵ_ω.
   - If δ = β + 1, then ℵ_{β+1} = (ℵ_β)⁺. This is proved directly from the strict monotonicity of ℵ and the fact that every infinite cardinal is an aleph. So P = (ℵ_β)⁺ with ℵ_ω ≤ ℵ_β. An infinite successor cardinal is regular, which proves part (2).
5. Suppose δ is a nonzero limit. Since δ is countable, some h : ℕ → δ maps onto δ. Let S = Σₙ ℵ_{h(n)}.
   - First, S ≥ ℵ_δ. Suppose instead S < ℵ_δ. S is not finite, because ℵ₀ is one of the summands. So S = ℵ_γ for some γ < δ. Since δ is a limit, γ+1 < δ. Then ℵ_{γ+1} is a summand, so ℵ_{γ+1} ≤ S = ℵ_γ, which is impossible.
   - König's inequality gives S < ∏ₙ ℵ_δ = P^(ℵ₀).
   - P^(ℵ₀) = 2^(ℵ_ω·ℵ₀) = 2^(ℵ_ω) = P.

   Together these give P < P, a contradiction. So δ is not a limit.

## Why the hypothesis is needed
Part (1) fails without the hypothesis. If 2^(ℵ_ω) ≥ ℵ_{ω₁}, then all the ℵ_β with β < ω₁ lie below 2^(ℵ_ω), and there are uncountably many of them.

Part (2) depends on δ being countable, and only the hypothesis gives that. The limit case is ruled out because δ is the range of a sequence indexed by ℕ, and then König's theorem together with P^(ℵ₀) = P gives a contradiction. The ZFC bound ℵ_{ω₄} still allows δ to have ℵ₃ predecessors. In that case no sum over ℕ reaches ℵ_δ, and the argument does not apply.

```lean
/-- If ℵ_ω is a strong limit, then only countably many cardinals lie below 2^(ℵ_ω),
and 2^(ℵ_ω) is a regular successor cardinal λ⁺ with λ ≥ ℵ_ω. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Set.Iio ((2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0})).Countable ∧
    ∃ l : Cardinal.{0}, Cardinal.aleph.{0} Ordinal.omega0.{0} ≤ l ∧
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} = Order.succ l ∧
      Cardinal.IsRegular (Order.succ l)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English matches Result. Part 1 says only countably many cardinals lie below 2^ℵ_ω. Part 2 says 2^ℵ_ω = λ⁺ with λ ≥ ℵ_ω, and λ⁺ is regular. The English doesn't claim more than that.

**FROM_WILD: NO.** Neither part actually needs the wild hypothesis.
- **Part 1 just restates the hypothesis.** Only countably many cardinals below ℵ_δ is the same as δ < ω₁, which is the same as ℵ_δ < ℵ_{ω₁}. Part 1 is the hypothesis written in another form, so the "needed" direction is circular.
- **Part 2 already follows in ZFC from the known bound.** The write-up says the ZFC bound ℵ_{ω₄} leaves the limit case open. That is wrong:
  - König gives cf(2^ℵ_ω) > ℵ_ω.
  - Shelah's ZFC theorem gives 2^ℵ_ω < ℵ_{ω₄} when ℵ_ω is a strong limit. Any limit cardinal ℵ_δ with δ < ω₄ has cofinality cf(δ) ≤ ℵ₃ < ℵ_ω, so 2^ℵ_ω can't be a limit cardinal. It is therefore a successor λ⁺ with λ ≥ ℵ_ω, and a successor cardinal is automatically regular.
  - Alternatively, Shelah's identity 2^ℵ_ω = max pcf{ℵ_n} already makes it regular, and a regular cardinal below ℵ_{ω₄} can't be weakly inaccessible.

  So Result = (restatement of H) ∧ (a ZFC consequence of Shelah's known bound). The hypothesis only does decorative work: its sole role in the proof is to make δ countable so one particular König sum works, and the known theorem makes that unnecessary.

**NOVELTY: KNOWN.** Both ingredients are standard:
- the ℵ_{ω₄} bound and 2^ℵ_ω = max pcf{ℵ_n} (Shelah's Sh400; Jech's exposition);
- 2^ℵ_ω = ℵ_ω^ℵ₀ under strong limit, plus König's cofinality inequality.

These sources also say 2^ℵ_ω < ℵ_{ω₁} holds in every known model where SCH fails at ℵ_ω. I didn't find anything new in Result.

Search: "Shelah 2^aleph_omega < aleph_omega_4 strong limit pcf König cofinality 2^kappa".

Sources:
- [Jech, Singular cardinal problem: Shelah's theorem on 2^ℵ_ω](https://personal.science.psu.edu/txj1/preprints/omega4.pdf)
- [Power set at ℵ_ω: On a theorem of Woodin (arXiv 1601.04141)](https://arxiv.org/pdf/1601.04141)
- [FOM: shelah](https://cs.nyu.edu/pipermail/fom/2000-August/004236.html)
- [Shelah, arXiv math/9201251](https://arxiv.org/pdf/math/9201251)
- [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
