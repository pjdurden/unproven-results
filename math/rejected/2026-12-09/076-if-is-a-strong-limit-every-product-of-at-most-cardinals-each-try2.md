# If ℵ_ω is a strong limit, every product of at most ℵ_ω cardinals, each at most ℵ_ω, is below ℵ_{ω₁}

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-every-product-of-at-most-cardinals-each-try2.lean](076-if-is-a-strong-limit-every-product-of-at-most-cardinals-each-try2.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Take any index set I with |I| ≤ ℵ_ω and any family of cardinals (κ_i)_{i∈I} with every κ_i ≤ ℵ_ω. Then the infinite product ∏_{i∈I} κ_i is strictly smaller than ℵ_{ω₁}.

Some special cases:
- ∏_{n<ω} ℵ_n < ℵ_{ω₁}
- ℵ_ω^{ℵ_0} < ℵ_{ω₁}
- ℵ_ω^{ℵ_ω} < ℵ_{ω₁}

Each of these is a product of up to ℵ_ω factors, and each factor can be as large as ℵ_ω, yet the product never reaches the ω₁-th aleph.

## How it follows from the hypothesis
1. Since ℵ_0 ≤ ℵ_ω, the cardinal ℵ_ω is nonzero and satisfies ℵ_ω · ℵ_ω = ℵ_ω.
2. Monotonicity of products: ∏_i κ_i ≤ ∏_i ℵ_ω = ℵ_ω^{|I|}.
3. Since |I| ≤ ℵ_ω and ℵ_ω ≠ 0, we get ℵ_ω^{|I|} ≤ ℵ_ω^{ℵ_ω}.
4. By Cantor, ℵ_ω < 2^{ℵ_ω}, so ℵ_ω^{ℵ_ω} ≤ (2^{ℵ_ω})^{ℵ_ω}.
5. Exponent laws and step 1 give (2^{ℵ_ω})^{ℵ_ω} = 2^{ℵ_ω · ℵ_ω} = 2^{ℵ_ω}.
6. Putting these together, ∏_i κ_i ≤ 2^{ℵ_ω}. Because ℵ_ω is a strong limit, the hypothesis gives 2^{ℵ_ω} < ℵ_{ω₁}, and that finishes the proof.

## Why the hypothesis is needed
Set I to be a set of size ℵ_ω and let every κ_i = 2. The product is then 2^{ℵ_ω}, so the Result gives back the hypothesis exactly. This means the Result can be no easier than Shelah's open ℵ_ω problem. ZFC alone only gives bounds such as ℵ_{ω₄}, which say nothing about where ℵ_{ω₁} sits. The Result is the bound on 2^{ℵ_ω} extended to a statement about every product of at most ℵ_ω cardinals, each at most ℵ_ω, including ∏ℵ_n, ℵ_ω^{ℵ_0} and ℵ_ω^{ℵ_ω}. The step that does the real work is the collapse ℵ_ω^{ℵ_ω} = 2^{ℵ_ω}.

```lean
/-- If ℵ_ω is a strong limit, then every product of at most ℵ_ω cardinals,
each at most ℵ_ω, is strictly below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ (ι : Type) (f : ι → Cardinal.{0}),
      Cardinal.mk ι ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      (∀ i, f i ≤ Cardinal.aleph.{0} Ordinal.omega0.{0}) →
      Cardinal.prod f < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim and the Lean `Result` say the same thing: assume ℵ_ω is a strong limit; then for any index type ι with |ι| ≤ ℵ_ω and any f : ι → Cardinal with every f i ≤ ℵ_ω, ∏ f i < ℵ_{ω₁}. The Lean code writes ω₁ as `(aleph 1).ord`, which is the right ordinal. Everything sits in universe 0, as in `Hypothesis`. The English adds nothing beyond the Lean.
- **FROM_WILD: NO, because Result is a restatement of Hypothesis.** The submission's own "Why the hypothesis is needed" section shows this. Take I of size ℵ_ω and every κ_i = 2, and Result gives back Hypothesis exactly. The other direction is ordinary ZFC cardinal arithmetic: ∏κ_i ≤ ℵ_ω^{ℵ_ω} = 2^{ℵ_ω}, since 2 ≤ ℵ_ω < 2^{ℵ_ω} and ℵ_ω·ℵ_ω = ℵ_ω. So in ZFC, Result ⇔ Hypothesis, and the proof just passes the open bound along through textbook exponent laws. Calling the "collapse" ℵ_ω^{ℵ_ω} = 2^{ℵ_ω} the step that does the real work oversells it; the identity holds for every infinite cardinal. The special cases add nothing either. ∏ℵ_n ≤ ℵ_ω^{ℵ_0} ≤ 2^{ℵ_ω}, and under the strong-limit assumption 2^{ℵ_ω} = ℵ_ω^{ℵ_0} is already a standard fact. The hypothesis is the whole content, and nothing new is derived from it.
- **NOVELTY: KNOWN.** Result is the open problem stated in different words. The literature already treats ℵ_ω^{ℵ_0} as the same quantity as 2^{ℵ_ω} when ℵ_ω is a strong limit. For example, arXiv 1601.04141 notes 2^{ℵ_ω} = ℵ_ω^{ℵ_0} and gives Shelah's bound in the form ℵ_ω^{ℵ_0} < max{ℵ_{ω₄}, (2^{ℵ_0})^+}. The ZFC bound 2^{ℵ_ω} < ℵ_{ω₄}, and the open question of whether the 4 can be lowered, are covered in the surveys below. Search: "aleph_omega strong limit 2^{aleph_omega} = aleph_omega^{aleph_0} bound aleph_{omega_4} Shelah".
- **Verdict: don't keep it.** It is the open problem in a different form, it carries no new mathematical content, and the reduction is trivial.

Sources:
- [Power set at ℵ_ω: On a theorem of Woodin (arXiv 1601.04141)](https://arxiv.org/pdf/1601.04141)
- [The power set function (arXiv math/0212405)](https://arxiv.org/pdf/math/0212405)
- [Possible pcf algebras (arXiv math/9412208)](https://arxiv.org/pdf/math/9412208)
- [Weak diamond and pcf theory (arXiv 2405.03142)](https://arxiv.org/pdf/2405.03142)
- [Pcf theory – Wikipedia](https://en.wikipedia.org/wiki/Pcf_theory)
