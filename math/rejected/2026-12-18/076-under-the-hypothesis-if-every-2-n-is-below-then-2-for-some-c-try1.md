# Under the hypothesis, if every 2^(ℵ_n) is below ℵ_ω, then 2^(ℵ_ω) = ℵ_α for some countable ordinal α > ω

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [076-under-the-hypothesis-if-every-2-n-is-below-then-2-for-some-c-try1.lean](076-under-the-hypothesis-if-every-2-n-is-below-then-2-for-some-c-try1.lean)

## Result
Suppose 2^(ℵ_n) < ℵ_ω for every natural number n. Then 2^(ℵ_ω) equals ℵ_α for some ordinal α with ω < α and card α ≤ ℵ₀. So the number of subsets of ℵ_ω is an aleph strictly above ℵ_ω whose index is a countable ordinal. The assumption only bounds 2^(ℵ_n) for the finite alephs ℵ_n.

## How it follows from the hypothesis
1. (`strongLimit_of`) If 2^(ℵ_n) < ℵ_ω for every n, then ℵ_ω is a strong limit. Take x < ℵ_ω. If x is finite, then 2^x is finite, so it is below ℵ_ω. If x is infinite, then x = ℵ_o for some ordinal o (`ex_aleph`). Since ℵ_o < ℵ_ω, we get o < ω, so o = n for some natural number n. The assumption then gives 2^x < ℵ_ω.
2. The hypothesis now gives 2^(ℵ_ω) < ℵ_{ω₁}.
3. 2^(ℵ_ω) is infinite, because ℵ₀ ≤ ℵ_ω < 2^(ℵ_ω) by Cantor. So 2^(ℵ_ω) = ℵ_α for some ordinal α (`ex_aleph`).
4. Cantor's inequality gives ℵ_ω < ℵ_α. Since ℵ is strictly monotone, ω < α.
5. From ℵ_α < ℵ_{ω₁}, monotonicity gives α < ω₁ = ord(ℵ₁). So card α < ℵ₁ = succ ℵ₀, which means card α ≤ ℵ₀.

## Why the hypothesis is needed
ZFC alone does not bound 2^(ℵ_ω) by an aleph with a countable index, even when every 2^(ℵ_n) is below ℵ_ω. The best bound ZFC proves is Shelah's ℵ_{ω₄}. Whether 2^(ℵ_ω) can reach ℵ_{ω₁} or more while ℵ_ω is a strong limit is the open problem. The upper bound in step 2 comes only from the hypothesis. The other steps turn the assumption into strong-limitness and turn the bound into a statement about a countable index.

```lean
/-- If every `2^(ℵ_n)` stays below `ℵ_ω`, then `2^(ℵ_ω)` is `ℵ_α` for a countable ordinal `α > ω`. -/
def Result : Prop :=
  (∀ n : ℕ, (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} (n : Ordinal.{0}) <
      Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∃ α : Ordinal.{0}, Ordinal.omega0.{0} < α ∧ α.card ≤ Cardinal.aleph0.{0} ∧
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} = Cardinal.aleph.{0} α
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Not worth keeping. Result is the Hypothesis restated in different words.**

- **Match.** The English claim says what Result says. Its opening "Under the hypothesis" is just framing. The bullet points match the Lean statement.
- **From the wild part.** The proof is a translation in both directions, with no added content:
  - The antecedent, ∀n, 2^ℵₙ < ℵ_ω, is the standard equivalent of "ℵ_ω is a strong limit." This is textbook: every infinite cardinal below ℵ_ω is some ℵₙ.
  - In the conclusion, "2^ℵ_ω = ℵ_α with α > ω and α countable" is just another way of writing ℵ_ω < 2^ℵ_ω < ℵ_{ω₁}. Cantor's theorem gives the lower bound for free. Every infinite cardinal is an aleph, and α < ω₁ holds exactly when α is countable.
  - So Result is Hypothesis plus routine bookkeeping. The open problem is used directly, not to reach anything new. Swapping in Shelah's proven ℵ_{ω₄} bound would give the matching weaker statement (index below ω₄), so the conjecture adds no consequence beyond its own wording.
- **Novelty.** The statement is Shelah's open ℵ_ω problem itself, discussed in Jech's ω₄ exposition and the pcf literature. I found no source using the "countable index" wording. That doesn't matter, because the reformulation is trivial.
- **Searches:** "Shelah aleph_omega strong limit 2^aleph_omega < aleph_omega_1 open problem countable index".
- **URLs:**
  - [Jech, the ω₄ bound](https://personal.science.psu.edu/txj1/preprints/omega4.pdf)
  - [Possible pcf algebras](https://arxiv.org/pdf/math/9412208)
  - [Cardinal arithmetic and Woodin cardinals](https://arxiv.org/pdf/math/0203081)
  - [Garti–Gitik–Shelah](https://arxiv.org/pdf/1812.05291)
  - [Pcf theory (Wikipedia)](https://en.wikipedia.org/wiki/Pcf_theory)
