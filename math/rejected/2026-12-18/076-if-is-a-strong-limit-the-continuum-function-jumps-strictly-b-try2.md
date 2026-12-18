# If ℵ_ω is a strong limit, the continuum function jumps strictly between ℵ_ω and every cardinal from ℵ_{ω₁} upward

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-the-continuum-function-jumps-strictly-b-try2.lean](076-if-is-a-strong-limit-the-continuum-function-jumps-strictly-b-try2.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then for every cardinal κ ≥ ℵ_{ω₁}, 2^(ℵ_ω) < 2^κ. In particular 2^(ℵ_ω) < 2^(ℵ_{ω₁}).

ZFC proves only that κ ↦ 2^κ is non-decreasing. By Easton's theorem, at regular cardinals it can stay constant across long intervals. So this Result rules out a plateau of the continuum function that starts at the first singular cardinal ℵ_ω and runs past ℵ_{ω₁}. For example, it excludes 2^(ℵ_ω) = 2^(ℵ_{ω₁}) = ℵ_{ω₁+1}.

## How it follows from the hypothesis
1. Assume ℵ_ω is a strong limit. The hypothesis gives 2^(ℵ_ω) < ℵ_{ω₁}.
2. Take any κ ≥ ℵ_{ω₁}. Then 2^(ℵ_ω) < ℵ_{ω₁} ≤ κ, so 2^(ℵ_ω) < κ.
3. By Cantor's theorem, κ < 2^κ. Chaining the inequalities gives 2^(ℵ_ω) < 2^κ.

## Why the hypothesis is needed
Without the hypothesis, ZFC only gives the weak inequality 2^(ℵ_ω) ≤ 2^κ for κ ≥ ℵ_ω. The strict inequality needs 2^(ℵ_ω) to sit strictly below ℵ_{ω₁}. Shelah's proven bound, 2^(ℵ_ω) < ℵ_{ω₄}, is not enough. It still allows 2^(ℵ_ω) to be ℵ_{ω₁+1}, and then 2^(ℵ_{ω₁}) = ℵ_{ω₁+1} would give equality at κ = ℵ_{ω₁}. Ruling out that case is exactly the open part of the problem: whether 2^(ℵ_ω) can reach ℵ_{ω₁} or beyond when ℵ_ω is a strong limit. So the conjectured cap is what makes the gap strict.

```lean
/-- If `ℵ_ω` is a strong limit, then `2^(ℵ_ω) < 2^κ` for every cardinal `κ ≥ ℵ_{ω₁}`:
the continuum function cannot stay flat from `ℵ_ω` up to `ℵ_{ω₁}` or beyond. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ κ : Cardinal.{0}, Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord ≤ κ →
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) < (2 : Cardinal.{0}) ^ κ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES: The English statement matches the Lean Result. The proof is one line: the hypothesis gives 2^ℵ_ω < ℵ_{ω₁} ≤ κ, and Cantor's theorem gives κ < 2^κ. The conjecture is used only to supply a single inequality, which is then weakened through Cantor's theorem, so its depth plays no part in the argument. Result is a strictly weaker corollary of the hypothesis. The usual "2^x < κ ≤ y implies 2^x < 2^y" step dresses that corollary up as a new statement about the continuum function.

I don't see a ZFC proof of the Result. König's theorem gives cf(2^ℵ_ω) > ℵ_ω, so the identity (2^{ℵ_{ω₁}})^{ℵ₁} = 2^{ℵ_{ω₁}} does not force a strict gap. Shelah's bound of ℵ_{ω₄} does not rule out 2^ℵ_ω = 2^{ℵ_{ω₁}} = ℵ_{ω₁+1}. So the statement is probably not a ZFC theorem. Still, it is just a weakening of the open problem and not worth keeping.

On novelty, I found no paper stating this particular corollary. It is too trivial for anyone to publish separately. The search confirmed the following:
- The ℵ_ω question is still open: is it consistent that ℵ_ω is a strong limit with 2^ℵ_ω > ℵ_{ω₁}?
- When ℵ_ω is a strong limit, Shelah's bound is 2^ℵ_ω < min(ℵ_{(2^ℵ₀)^+}, ℵ_{ω₄}).
- Magidor and Shelah showed that 2^ℵ_ω = ℵ_{ω+α+1} is consistent for every countable α.

Sources: [Shelah's bounds at ℵ_ω](https://arxiv.org/pdf/2612.14263), [Power set at ℵ_ω (Golshani)](https://arxiv.org/pdf/1601.04141), [Cardinal arithmetic and Woodin cardinals](https://arxiv.org/pdf/math/0203081), [Shelah, On what I do not understand](https://arxiv.org/pdf/math/9906113), [Possible pcf algebras](https://arxiv.org/pdf/math/9412208), [Pcf theory (Wikipedia)](https://en.wikipedia.org/wiki/Pcf_theory)
