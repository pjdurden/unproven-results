# Under Shelah's bound, all function spaces between sets of size at most ℵ_ω have fewer than ℵ_{ω₁} elements

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [076-under-shelah-s-bound-all-function-spaces-between-sets-of-siz-try1.lean](076-under-shelah-s-bound-all-function-spaces-between-sets-of-siz-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Take any two sets A and B, each of size at most ℵ_ω. Then the set of all functions from B to A has size strictly below ℵ_{ω₁}. In cardinal terms: κ^μ < ℵ_{ω₁} whenever κ, μ ≤ ℵ_ω.

This one statement covers every case of cardinal exponentiation among sets of size at most ℵ_ω. That includes ℵ_n^{ℵ_m}, ℵ_ω^{ℵ_0} (the number of countable sequences from ℵ_ω) and ℵ_ω^{ℵ_ω}. All of them end up below ℵ_{ω₁}.

## How it follows from the hypothesis
1. The number of functions from B to A is #A ^ #B (`Cardinal.power_def`).
2. Since #A ≤ ℵ_ω, raising both sides to the same power gives #A^#B ≤ ℵ_ω^#B.
3. Since ℵ_ω ≠ 0 and #B ≤ ℵ_ω, the exponent can be raised: ℵ_ω^#B ≤ ℵ_ω^ℵ_ω.
4. Since ℵ_ω is infinite, ℵ_ω^ℵ_ω = 2^ℵ_ω (`Cardinal.power_self_eq`).
5. If ℵ_ω is a strong limit, the hypothesis gives 2^ℵ_ω < ℵ_{ω₁}. Chaining steps 2 to 5 gives #(B → A) < ℵ_{ω₁}.

## Why the hypothesis is needed
The Result implies the Hypothesis. Take A = Bool (2 elements) and B a set of size exactly ℵ_ω. Then #(B → A) = 2^ℵ_ω, so the Result says exactly what the Hypothesis says. The two statements are therefore equivalent. Proving the Result outright would settle Shelah's open ℵ_ω problem. The best bound currently proven is ℵ_{ω₄}, and ZFC alone does not place 2^ℵ_ω below ℵ_{ω₁}.

```lean
/-- If ℵ_ω is a strong limit, every function space `B → A` with `#A, #B ≤ ℵ_ω`
has cardinality below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ (A B : Type),
      Cardinal.mk A ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      Cardinal.mk B ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      Cardinal.mk (B → A) < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The main claim, κ^μ < ℵ_{ω₁} for every κ, μ ≤ ℵ_ω when ℵ_ω is a strong limit, is exactly what `Result` says. But the English also says "ZFC alone does not place 2^ℵ_ω below ℵ_{ω₁}." That is an independence claim, and it isn't known. The literature treats the problem as open in both directions: nobody has shown it consistent that 2^ℵ_ω > ℵ_{ω₁} with ℵ_ω a strong limit. In all known models where SCH fails at ℵ_ω, the value of 2^ℵ_ω is below ℵ_{ω₁}. The title "Under Shelah's bound" is also misleading. Shelah's proven bound is ℵ_{ω₄}, while the hypothesis here is the open ℵ_{ω₁} conjecture. Because the English says more than the result supports, this is a NO.
- **FROM_WILD:** The derivation itself admits this is a restatement. For any infinite κ and any μ with 1 ≤ μ ≤ κ, we have κ^μ ≤ κ^κ = 2^κ. That is basic ZFC cardinal arithmetic, and the case μ = 0 is trivial. Setting A = Bool gives the hypothesis back. So `Result` is just the `Hypothesis` written in a different form. The hypothesis is used whole, but the result adds no consequence of it. This is the "restatement" case, so the answer is NO.
- **NOVELTY:** The bound κ^μ ≤ 2^{ℵ_ω} for κ, μ ≤ ℵ_ω is textbook material (Jech, ch. 5). With it, the statement is just Shelah's open problem itself. Search: "Shelah aleph_omega strong limit 2^aleph_omega < aleph_omega_4 open problem aleph_omega_1". This confirmed the ℵ_{ω₄} bound, confirmed that the ℵ_{ω₁} question is still open, and found no independence result.
- **Verdict:** Don't keep it. It is a disguised restatement of the hypothesis, and its explanatory text claims an independence result nobody has proven.

Sources:
- [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
- [The singular world of singular cardinals (arXiv 1409.4940)](https://arxiv.org/pdf/1409.4940)
- [PCF Theory (arXiv math/0501308)](https://arxiv.org/pdf/math/0501308)
- [The power set function (arXiv math/0212405)](https://arxiv.org/pdf/math/0212405)
- [Failure of Approachability at the Successor of the first Singular (arXiv 2503.18898)](https://arxiv.org/pdf/2503.18898)
- [FOM: shelah](https://cs.nyu.edu/pipermail/fom/2000-August/004236.html)
