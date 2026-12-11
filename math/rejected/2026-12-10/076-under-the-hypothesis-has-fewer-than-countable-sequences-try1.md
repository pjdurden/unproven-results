# Under the ℵ_ω hypothesis, ℵ_ω has fewer than ℵ_{ω₁} countable sequences

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [076-under-the-hypothesis-has-fewer-than-countable-sequences-try1.lean](076-under-the-hypothesis-has-fewer-than-countable-sequences-try1.lean)

## Result
If ℵ_ω is a strong limit cardinal, then ℵ_ω^{ℵ₀} < ℵ_{ω₁}. In words, there are fewer than ℵ_{ω₁} countable sequences of elements of ℵ_ω, so ℵ_ω also has fewer than ℵ_{ω₁} countable subsets.

ZFC alone only gives the Silver/Shelah-type bounds, and the best of these is ℵ_{ω₄}. ℵ_ω has countable cofinality, so König's theorem forces ℵ_ω^{ℵ₀} > ℵ_ω. The size of this power is exactly the quantity that pcf theory studies.

## How it follows from the hypothesis
1. Assume ℵ_ω is a strong limit. The hypothesis then gives 2^{ℵ_ω} < ℵ_{ω₁}.
2. ℵ₀ ≤ ℵ_ω.
3. By Cantor's theorem, ℵ_ω ≤ 2^{ℵ_ω}.
4. Exponentiation is monotone in the base, so ℵ_ω^{ℵ₀} ≤ (2^{ℵ_ω})^{ℵ₀}.
5. (2^{ℵ_ω})^{ℵ₀} = 2^{ℵ_ω · ℵ₀}, and ℵ_ω · ℵ₀ = ℵ_ω because ℵ_ω is infinite. So (2^{ℵ_ω})^{ℵ₀} = 2^{ℵ_ω}.
6. Chaining steps 4, 5 and 1 gives ℵ_ω^{ℵ₀} ≤ 2^{ℵ_ω} < ℵ_{ω₁}.

## Why the hypothesis is needed
ZFC does not prove that ℵ_ω^{ℵ₀} < ℵ_{ω₁}, even when ℵ_ω is a strong limit. When ℵ_ω is a strong limit, 2^{ℵ_ω} equals ℵ_ω^{cf ℵ_ω}, which is ℵ_ω^{ℵ₀}. So under the strong-limit assumption the Result is the same statement as the open ℵ_ω problem, just in a different form. Proving it without the hypothesis would solve Shelah's problem. Unconditionally, the best known bound is ℵ_ω^{ℵ₀} < ℵ_{ω₄}. The only nontrivial input above is the hypothesis. Every other step is elementary cardinal arithmetic.

```lean
/-- If ℵ_ω is a strong limit, the number of countable sequences from ℵ_ω,
namely ℵ_ω ^ ℵ₀, is below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ Cardinal.aleph0.{0} <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The headline claim "if ℵ_ω is a strong limit, then ℵ_ω^ℵ₀ < ℵ_{ω₁}" is exactly what Result says. The Lean encoding is correct: `(aleph 1).ord` is ω₁, so `aleph (aleph 1).ord` is ℵ_{ω₁}. The add-on about "fewer than ℵ_{ω₁} countable subsets" follows trivially and adds nothing. One sentence in the commentary is wrong, though it is not part of the claim: "Unconditionally, the best known bound is ℵ_ω^ℵ₀ < ℵ_{ω₄}." Without the strong-limit assumption, ZFC only gives ℵ_ω^ℵ₀ < max((2^ℵ₀)^+, ℵ_{ω₄}), because 2^ℵ₀ can be arbitrarily large. The ℵ_{ω₄} bound alone needs the strong-limit assumption, or at least 2^ℵ₀ < ℵ_ω.
- **From the wild part: no.** The Result is just the Hypothesis restated. If ℵ_ω is a strong limit, then 2^ℵ_ω = ℵ_ω^{cf ℵ_ω} = ℵ_ω^ℵ₀, so the Result and the Hypothesis are the same statement. The submission says so itself ("the Result is the same statement as the open ℵ_ω problem, just in a different form"). The derivation is Cantor's theorem, monotonicity of exponentiation and (2^κ)^ℵ₀ = 2^κ. Those steps only weaken 2^ℵ_ω to ℵ_ω^ℵ₀ and add no content. It is a cosmetic rewrite of the open problem, not a consequence of it. Reject.
- **Novelty: known.** It is Shelah's ℵ_ω problem in its standard form. The ℵ_{ω₄} bound is the known pcf result, and it is well known that 2^ℵ_ω = ℵ_ω^ℵ₀ under the strong-limit assumption. The question of whether ℵ_{ω₄} can be lowered to ℵ_{ω₁} is listed as a major open problem in the singular-cardinals literature.
- **Search:** one search, "Shelah aleph_omega strong limit 2^aleph_omega < aleph_omega_4 aleph_omega^aleph_0 open problem aleph_omega_1". Sources: [The singular world of singular cardinals](https://arxiv.org/pdf/1409.4940), [PCF Theory (Kojman)](https://arxiv.org/pdf/math/0501308), [The power set function](https://arxiv.org/pdf/math/0212405), [Failure of Approachability…](https://arxiv.org/pdf/2503.18898), [FOM: shelah](https://cs.nyu.edu/pipermail/fom/2000-August/004236.html), [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory).
- **Verdict:** not worth keeping.
