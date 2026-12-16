# Under linear independence of zeta zeros, Cauchy's functional equation has solutions with arbitrary prescribed values at the zero heights

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [005-under-linear-independence-of-zeta-zeros-cauchy-s-functional-try2.lean](005-under-linear-independence-of-zeta-zeros-cauchy-s-functional-try2.lean)

## Result

Call `φ : ℝ → ℝ` additive if `φ(x + y) = φ(x) + φ(y)` for all real `x, y`. This is Cauchy's functional equation, with no measurability or continuity assumed.

Result: for every assignment `f` of a real number to each positive ordinate of a nontrivial zero of the Riemann zeta function, there is an additive `φ : ℝ → ℝ` with `φ(γ) = f(γ)` at every such ordinate `γ`, simultaneously for all of them.

Additive functions are rigid on any set carrying integer relations, yet they are completely unconstrained on the set of zero heights. A concrete consequence, proved below from the Result alone as `sum_injective`, is that two different finite sets of zero heights never have the same sum.

The Result is equivalent to the hypothesis. The converse is proved below as `reverse`.

## How it follows from the hypothesis

1. Let `v` be the inclusion of the set of positive ordinates into `ℝ`, viewed as a vector space over `ℚ`. Let `L_v` be the map sending a finitely supported family of rational coefficients `c` to the real number `∑ c(γ) γ`. The hypothesis says that `L_v` is injective, so its kernel is trivial.
2. An injective linear map between vector spaces has a linear left inverse. This gives a `ℚ`-linear map `g`, defined on all of `ℝ`, with `g(L_v(c)) = c` for every `c`. This step uses the axiom of choice.
3. Each ordinate is `γ = L_v(e_γ)`, where `e_γ` is the coefficient family equal to `1` at `γ` and `0` elsewhere. Hence `g(γ) = e_γ`, so `g` reads off coordinates relative to the zero heights.
4. Given the prescription `f`, let `L_f(c) = ∑ c(γ) f(γ)` and set `Φ = L_f ∘ g`. Then `Φ(γ) = L_f(e_γ) = f(γ)` at every ordinate.
5. A `ℚ`-linear map is additive, so `φ = Φ` solves Cauchy's equation and realizes `f`. This proves the Result.
6. For the corollary, take finite sets `A, B` of ordinates with equal sums, and prescribe the value `1` at one ordinate `j` and `0` at all others. Applying the resulting additive `φ` to both sums shows that `j ∈ A` exactly when `j ∈ B`. Hence `A = B`.

## Why the hypothesis is needed

Every additive `φ` commutes with multiplication by rationals. Suppose the ordinates satisfied a nontrivial rational relation `a₁γ₁ + ... + a_kγ_k = 0`. Then every realizable prescription would satisfy `a₁f(γ₁) + ... + a_kf(γ_k) = 0`. The prescription equal to `1` at some `γ_j` with `a_j ≠ 0`, and `0` at the other ordinates, violates this and could not be realized.

So a single rational relation among the zero heights would make the Result false. The theorem `reverse` carries out this argument and recovers the full hypothesis from the Result. An unconditional proof of the Result would therefore be a proof of the linear independence conjecture, which is open.

```lean
/-- A solution of Cauchy's functional equation: an additive map `ℝ → ℝ`, with no
regularity assumed. -/
def IsAdditive (φ : ℝ → ℝ) : Prop := ∀ x y : ℝ, φ (x + y) = φ x + φ y

/-- Every assignment of real values to the positive ordinates of the nontrivial zeros of
the Riemann zeta function is realized, simultaneously at all of them, by a solution of
Cauchy's functional equation. -/
def Result : Prop :=
  ∀ f : zetaZeroOrdinates → ℝ, ∃ φ : ℝ → ℝ,
    IsAdditive φ ∧ ∀ γ : zetaZeroOrdinates, φ (γ : ℝ) = f γ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Verdict:** not worth keeping. The Result is the hypothesis rewritten through a textbook characterisation of linear independence.

**MATCH**
- The displayed claim is the Lean `Result`: for every `f` on the ordinates, there is one additive `φ : ℝ → ℝ` with `φ(γ) = f(γ)` at all of them. The quantifiers agree, no regularity is assumed, and the ordinates are treated as a set, without multiplicity.
- The write-up also asserts the converse (`reverse`) and distinct finite subset sums (`sum_injective`). Neither is part of `Result`. They are presented as separate theorems whose Lean code was not shown to me, so this YES does not cover them.
- The corollary is strictly weaker than the hypothesis, because it only excludes relations with coefficients in {-1, 0, 1}.

**FROM_WILD**
- The Result is not known unconditionally, since it is equivalent to the open conjecture. It fails because it is a restatement.
- Additive maps ℝ → ℝ are exactly the ℚ-linear maps. For any subset S of a ℚ-vector space, S is linearly independent if and only if every function S → ℝ extends to a ℚ-linear map. The Result is this equivalence with S set to the zeta ordinates.
- Nothing about zeta is used: no zero location, counting, explicit formula or analytic property. Replacing `zetaZeroOrdinates` with any set of reals leaves the proof unchanged.
- The write-up itself says "The Result is equivalent to the hypothesis." That shows the hypothesis is needed, but also that nothing new is derived from it.

**NOVELTY**
- I ran three standard web searches, covering:
  - additive functions with prescribed values on ℚ-independent sets or Hamel bases
  - linear independence of zeta ordinates combined with Cauchy's equation
  - Hamel-basis or functional reformulations of the conjecture
- The mechanism is classical. Any function on a Hamel basis extends uniquely to an additive function (Hamel, 1905), and an independent set extends to a basis. The search summaries report this extension theorem in:
  - https://arxiv.org/pdf/1904.05018
  - https://link.springer.com/article/10.1007/s00010-023-00976-9
  - https://en.wikipedia.org/wiki/Cauchy%27s_functional_equation (gives the 1905 attribution)
- I found no source stating it specifically for zeta zeros. I still mark it KNOWN, because that version only substitutes a particular set into the classical theorem.
- The zeta-side results covered the conjecture itself and its links to the Mertens function, not this reformulation:
  - https://arxiv.org/pdf/1209.3843
  - https://arxiv.org/pdf/2311.04860
  - https://arxiv.org/pdf/2112.08234
- I relied on search summaries and did not open the papers in full.
