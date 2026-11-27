# If ℵ_ω is a strong limit, then 2^κ > 2^(ℵ_ω) for every κ ≥ ℵ_{ω₁}

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-then-2-2-for-every-try2.lean](076-if-is-a-strong-limit-then-2-2-for-every-try2.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then 2^κ is strictly larger than 2^(ℵ_ω) for every cardinal κ ≥ ℵ_{ω₁}. In particular 2^(ℵ_ω) < 2^(ℵ_{ω₁}). Monotonicity of κ ↦ 2^κ alone only gives ≤ here.

## How it follows from the hypothesis
1. Assume ℵ_ω is a strong limit and let κ ≥ ℵ_{ω₁}.
2. The hypothesis gives 2^(ℵ_ω) < ℵ_{ω₁}.
3. Chaining with the assumption gives 2^(ℵ_ω) < ℵ_{ω₁} ≤ κ.
4. Cantor's theorem gives κ < 2^κ.
5. Combining steps 3 and 4 gives 2^(ℵ_ω) < 2^κ.

## Why the hypothesis is needed
ZFC proves 2^(ℵ_ω) ≤ 2^κ for κ ≥ ℵ_ω, but not the strict inequality. Strict monotonicity of the continuum function fails in general. For example, 2^(ℵ_0) = 2^(ℵ_1) is consistent.

Suppose ℵ_ω is a strong limit and 2^(ℵ_ω) = 2^(ℵ_{ω₁}). Then 2^(ℵ_ω) > ℵ_{ω₁}. Ruling this out with the ZFC methods behind the known bound would need that bound pushed down from ℵ_{ω₄} to below ℵ_{ω₁}. The hypothesis closes this gap.

The converse does not follow. Strictness at ℵ_{ω₁} is compatible with 2^(ℵ_ω) lying anywhere below 2^(ℵ_{ω₁}). So the Result is a genuine consequence, not a reformulation.

```lean
/-- If ℵ_ω is a strong limit cardinal, the continuum function jumps strictly
above 2^(ℵ_ω) at every cardinal κ ≥ ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ κ : Cardinal.{0}, Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord ≤ κ →
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) <
        (2 : Cardinal.{0}) ^ κ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH.** The English claim says the same thing as the Lean Result: assume ℵ_ω is a strong limit; then for every κ ≥ ℵ_{ω₁}, 2^(ℵ_ω) < 2^κ. The "in particular" statement about κ = ℵ_{ω₁} is just a special case, and the remark about monotonicity is commentary, not an extra claim. Both use universe 0, ω = omega0 and ω₁ = (ℵ₁).ord, which is standard.
- **FROM_WILD: why NO.** The Result is a weakening of the Hypothesis, not a consequence that needs it in any real way. The argument is: hypothesis, then the bound κ ≥ ℵ_{ω₁}, then Cantor's theorem κ < 2^κ. That is one chain of inequalities. All the strength comes from restating the hypothesis, and Cantor's theorem adds nothing deep. The Result only compares two powers of 2, which is much weaker than the hypothesis's bound on 2^(ℵ_ω) itself. The writeup's "Why the hypothesis is needed" section doesn't fix this. It shows the Result may not be provable in ZFC, which I could not settle either way. It does not show the Result is a consequence that actually uses the hypothesis. The fact that the converse fails only confirms the Result is weaker. Not worth keeping.
- **Known mathematics.** Shelah proved in ZFC that if ℵ_ω is a strong limit, then 2^(ℵ_ω) < ℵ_{ω₄} and 2^(ℵ_ω) < ℵ_{(2^ℵ₀)^+}. Combined with Cantor's theorem, that already gives the Result for every κ ≥ ℵ_{ω₄}. Only the range ℵ_{ω₁} ≤ κ < ℵ_{ω₄} actually needs the hypothesis, and there it is used only through the same chain of inequalities.
- **Search.** One standard search: aleph_omega strong limit 2^{ℵ_ω} vs 2^{ℵ_{ω₁}}, strict inequality, Shelah. It found nothing that states this strict comparison explicitly, so NOT FOUND. That reflects how trivial the corollary is, not that it is new.

Sources:
- [Jech, the ℵ_{ω₄} bound (preprint)](https://personal.science.psu.edu/txj1/preprints/omega4.pdf)
- [Shelah, Cardinal Arithmetic for Skeptics (arXiv math/9201251)](https://arxiv.org/pdf/math/9201251)
- [Collection of abstracts of Shelah's papers](https://arxiv.org/pdf/2209.01617)
- [Consecutive singular cardinals and the continuum function](https://arxiv.org/pdf/1112.1890)
