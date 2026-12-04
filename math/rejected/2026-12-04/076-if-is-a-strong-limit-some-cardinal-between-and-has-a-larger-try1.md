# If ℵ_ω is a strong limit, some cardinal between ℵ_ω and ℵ_{ω₁} has a larger power set than ℵ_ω

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-some-cardinal-between-and-has-a-larger-try1.lean](076-if-is-a-strong-limit-some-cardinal-between-and-has-a-larger-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Then there is a cardinal κ with ℵ_ω < κ < ℵ_{ω₁} and 2^(ℵ_ω) < 2^κ. So the continuum function κ ↦ 2^κ does not stay constant on the interval (ℵ_ω, ℵ_{ω₁}). Somewhere below ℵ_{ω₁} it strictly increases past the value it takes at ℵ_ω.

## How it follows from the hypothesis
1. Assume ℵ_ω is a strong limit. Take κ = 2^(ℵ_ω).
2. Cantor's theorem gives ℵ_ω < 2^(ℵ_ω) = κ.
3. The hypothesis, applied to the strong-limit assumption, gives κ = 2^(ℵ_ω) < ℵ_{ω₁}.
4. Cantor's theorem applied to κ gives 2^(ℵ_ω) = κ < 2^κ.
5. So κ lies strictly between ℵ_ω and ℵ_{ω₁}, and its power set is strictly larger than that of ℵ_ω.

## Why the hypothesis is needed
Without the hypothesis, the best known ZFC bound for a strong limit ℵ_ω is Shelah's 2^(ℵ_ω) < ℵ_{ω₄}. That bound still allows 2^(ℵ_ω) ≥ ℵ_{ω₁}. In that case nothing known rules out 2^κ = 2^(ℵ_ω) for every κ in (ℵ_ω, ℵ_{ω₁}): Easton-style behaviour, where 2^κ is constant on a long interval of cardinals, is generally consistent. ZFC does not settle whether 2^(ℵ_ω) can reach ℵ_{ω₁}, so it cannot rule out that constant behaviour either. The hypothesis is what puts the witness 2^(ℵ_ω) below ℵ_{ω₁}, and the result then follows from Cantor's theorem.

```lean
/-- If ℵ_ω is a strong limit cardinal, the continuum function strictly grows
somewhere in the interval (ℵ_ω, ℵ_{ω₁}): some κ in that interval has 2^(ℵ_ω) < 2^κ. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ κ : Cardinal.{0},
      Cardinal.aleph.{0} Ordinal.omega0.{0} < κ ∧
      κ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord ∧
      (2 : Cardinal.{0}) ^ (Cardinal.aleph.{0} Ordinal.omega0.{0}) < (2 : Cardinal.{0}) ^ κ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English claim says what Result says: if ℵ_ω is a strong limit, then some κ with ℵ_ω < κ < ℵ_{ω₁} has 2^ℵ_ω < 2^κ. It claims nothing extra.
- **Why FROM_WILD is NO.** Result is just a weaker restatement of the hypothesis. The proof takes κ = 2^ℵ_ω, so the hypothesis supplies the bound κ < ℵ_{ω₁} directly. The only other input is Cantor's theorem, used twice. Nothing else is involved. Result follows from the hypothesis (H) but does not imply it: 2^ℵ_ω could sit above ℵ_{ω₁} while some 2^{ℵ_{ω+n}} is larger still. So Result is a diluted version of H.
- **What would make it worth keeping.** Result would have value if it were provable in ZFC. As far as I know it is not. Breaking it would need 2^κ = 2^ℵ_ω for every κ below ℵ_{ω₁}, which forces 2^ℵ_ω ≥ ℵ_{ω₁}, and whether that can happen is the open problem. So it is open for the same reason H is. It is not an independent fact that H explains. The "why needed" section admits this. The proof gives no insight into pcf theory or cardinal arithmetic. This is a decorative use of H; discard it.
- **Small check on the write-up.** The "Why needed" section is accurate: the best known ZFC bound is 2^ℵ_ω < min(ℵ_{(2^ℵ₀)⁺}, ℵ_{ω₄}). Whether 2^ℵ_ω can be at least ℵ_{ω₁} for a strong limit ℵ_ω is open. The known consistency results (Magidor; Shelah, 2^ℵ_ω = ℵ_{ω+α+1} for countable α) all give values below ℵ_{ω₁}.
- **Search.** I ran one web search: "aleph_omega strong limit 2^aleph_omega < aleph_omega_1 continuum function strictly increases between aleph_omega and aleph_omega_1". It found no paper stating this particular "strict increase somewhere in (ℵ_ω, ℵ_{ω₁})" claim. That is unsurprising, since it is a trivial corollary that no one would publish. The setting is standard pcf theory.
  - [Power set at ℵ_ω: On a theorem of Woodin](https://arxiv.org/pdf/1601.04141)
  - [The power set function (Gitik)](https://arxiv.org/pdf/math/0212405)
  - [Consecutive singular cardinals and the continuum function](https://arxiv.org/pdf/1112.1890)
  - [Possible pcf algebras](https://arxiv.org/pdf/math/9412208)
  - [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
