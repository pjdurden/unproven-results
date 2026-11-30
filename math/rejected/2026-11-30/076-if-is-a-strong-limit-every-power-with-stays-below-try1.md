# If ℵ_ω is a strong limit, every power κ^μ with κ, μ ≤ ℵ_ω stays below ℵ_{ω₁}

- Hypothesis: #76 Sharp aleph-omega bound ([file](../../hypotheses/076-sharp-aleph-omega-bound.md), [Lean](../../formal/H076.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [076-if-is-a-strong-limit-every-power-with-stays-below-try1.lean](076-if-is-a-strong-limit-every-power-with-stays-below-try1.lean)

## Result
Suppose ℵ_ω is a strong limit cardinal. Take any cardinals κ and μ with κ ≤ ℵ_ω and μ ≤ ℵ_ω. Then κ^μ < ℵ_{ω₁}.

This one bound covers several quantities. It covers ℵ_ω^{ℵ₀}, the number of countable sequences from a set of size ℵ_ω. It covers ℵ_ω^{ℵ_ω}, the number of self-maps of such a set. It also covers every ℵ_n^{ℵ_m}. All of them land below ℵ_{ω₁}. The best bound proved for this family is ℵ_{ω₄}.

## How it follows from the hypothesis
1. ℵ₀ ≤ ℵ_ω, so ℵ_ω is infinite and therefore ℵ_ω ≠ 0.
2. Powers are monotone in the base: κ ≤ ℵ_ω gives κ^μ ≤ ℵ_ω^μ.
3. Powers are monotone in the exponent here because the base ℵ_ω is nonzero: μ ≤ ℵ_ω gives ℵ_ω^μ ≤ ℵ_ω^{ℵ_ω}.
4. For an infinite cardinal λ, λ^λ = 2^λ. So ℵ_ω^{ℵ_ω} = 2^{ℵ_ω}.
5. Applying the hypothesis to the strong-limit assumption gives 2^{ℵ_ω} < ℵ_{ω₁}. Chaining steps 2 to 5 gives κ^μ < ℵ_{ω₁}.

## Why the hypothesis is needed
Taking κ = 2 and μ = ℵ_ω in the Result gives back exactly the Hypothesis. The `reverse` theorem below proves this, so the Result is equivalent to the open problem. For a strong limit ℵ_ω, ZFC proves only 2^{ℵ_ω} < ℵ_{ω₄}. That fact is not in Mathlib, and ℵ_{ω₄} is the weaker bound anyway. Proving the Result outright would therefore settle Shelah's open ℵ_ω question.

```lean
/-- If ℵ_ω is a strong limit, every power κ^μ with κ, μ ≤ ℵ_ω is below ℵ_{ω₁}. -/
def Result : Prop :=
  Cardinal.IsStrongLimit (Cardinal.aleph.{0} Ordinal.omega0.{0}) →
    ∀ κ μ : Cardinal.{0},
      κ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      μ ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} →
      κ ^ μ < Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as the Lean `Result`: if ℵ_ω is a strong limit, then for all κ, μ ≤ ℵ_ω, κ^μ < ℵ_{ω₁}. `(Cardinal.aleph 1).ord` is ω₁, so the index is correct. The side remarks are accurate. Under strong limit, Shelah's ZFC bound is ℵ_{ω₄}, and the problem is open.
- **Not from the wild part.** The Result is equivalent to the Hypothesis. The write-up says so itself: the `reverse` theorem takes κ = 2. The forward direction uses only standard facts: κ^μ ≤ ℵ_ω^{ℵ_ω} = 2^{ℵ_ω}. So the Result is the Hypothesis stated for all κ and μ, which is a restatement and not a consequence. The hypothesis does all the work, but the step from it is trivial, with no new math in between. It is not worth keeping.
- **Novelty.** "Every κ^μ with κ, μ ≤ λ is at most 2^λ" is textbook cardinal arithmetic. With it, this statement is just the known open question, whether 2^{ℵ_ω} < ℵ_{ω₁} when ℵ_ω is a strong limit. Several sources state that question directly: Jech's ω₄ notes, Gitik's "The power set function", and Shelah's "Possible pcf algebras". Search used: "aleph_omega strong limit 2^aleph_omega < aleph_{omega_1} open problem Shelah aleph_{omega_4}".

Sources:
- [Wikipedia: Pcf theory](https://en.wikipedia.org/wiki/Pcf_theory)
- [Jech, the ω₄ bound (preprint)](https://personal.science.psu.edu/txj1/preprints/omega4.pdf)
- [Shelah, Possible pcf algebras](https://arxiv.org/pdf/math/9412208)
- [Gitik, The power set function](https://arxiv.org/pdf/math/0212405)
- [Failure of Approachability at the Successor of the first Singular](https://arxiv.org/pdf/2503.18898)
- [Garti–Gitik–Shelah, arXiv 1812.05291](https://arxiv.org/pdf/1812.05291)
