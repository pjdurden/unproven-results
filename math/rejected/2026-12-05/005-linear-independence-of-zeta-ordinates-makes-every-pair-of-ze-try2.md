# Linear independence of zeta ordinates makes every pair of zero oscillations reach every phase pair

- Hypothesis: #5 Linear independence of zeta zeros ([file](../../hypotheses/005-linear-independence-of-zeta-zeros.md), [Lean](../../formal/H005.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [005-linear-independence-of-zeta-ordinates-makes-every-pair-of-ze-try2.lean](005-linear-independence-of-zeta-ordinates-makes-every-pair-of-ze-try2.lean)

## Result
Take any two distinct positive ordinates γ₁ ≠ γ₂ of nontrivial zeros of ζ, any target phases θ₁, θ₂ ∈ ℝ and any ε > 0. Then there is a real t with

cos(γ₁ t − θ₁) = 1 exactly and cos(γ₂ t − θ₂) > 1 − ε.

So the phase curve t ↦ (γ₁t, γ₂t) mod 2π comes arbitrarily close to every point of the 2-torus. For example, with θ₁ = θ₂ = π the two zero-waves cos(γ₁t) + cos(γ₂t) get within any ε of −2. That is the two-wave form of the cancellation-defeating step behind Ingham's argument.

## How it follows from the hypothesis
1. (`no_rel`) Under linear independence over ℚ, for distinct ordinates a ≠ b and integers q ≠ 0 and p we have q·b ≠ p·a. Otherwise the coefficients p at a and −q at b give a vanishing ℚ-combination over a two-element `Finset` (from `linearIndependent_iff'`), which forces q = 0.
2. (`hβ` in `main`) With β = γ₂/γ₁, step 1 gives q·β − p ≠ 0 for every integer q > 0 and every integer p.
3. (`key`) Suppose q·β − p ≠ 0 for every q > 0 and every p. Then for any target x and any δ > 0 there are integers k and m with |kβ − m − x| < δ. Dirichlet's theorem (`Real.exists_int_int_abs_mul_sub_le`) gives q > 0 and p with e = qβ − p satisfying 0 < |e| < δ, where e ≠ 0 by step 2. Taking F = ⌊x/e⌋ and (k, m) = (Fq, Fp) gives kβ − m − x = −e·(x/e − F), and its absolute value is less than |e|.
4. (`main`) Apply step 3 with x = (θ₂ − θ₁β)/(2π) and δ = ε/8. Set t = (θ₁ + 2πk)/γ₁. Then γ₁t − θ₁ = 2πk, so its cosine is exactly 1.
5. A ring identity gives γ₂t − θ₂ − 2πm = 2π(kβ − m − x). The bound |cos u − cos v| ≤ |u − v| and cos(2πm) = 1 then give cos(γ₂t − θ₂) ≥ 1 − 2π·ε/8. Finally π ≤ 4 gives 2π·ε/8 ≤ ε.

## Why the hypothesis is needed
Without the hypothesis the Result can fail. If two ordinates had a rational ratio, say γ₂ = 3γ₁, then cos(γ₁t) = 1 forces γ₁t ∈ 2πℤ, so γ₂t ∈ 2πℤ as well. Then cos(γ₂t − π) = −1 and can never exceed 1 − ε. Nothing in current knowledge (or in Mathlib) rules out such a ratio between two zero ordinates. Linear independence is exactly what removes these resonances, and the density argument in steps 3 to 5 turns that into control of both phases at once.

```lean
/-- For any two distinct positive ordinates of nontrivial zeta zeros, the phase pair
`(γ₁ t, γ₂ t)` approaches every point of the torus: the first phase can be hit exactly
and the second approximated to within any `ε`. -/
def Result : Prop :=
  ∀ γ₁ ∈ zetaZeroOrdinates, ∀ γ₂ ∈ zetaZeroOrdinates, γ₁ ≠ γ₂ →
    ∀ θ₁ θ₂ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ,
      Real.cos (γ₁ * t - θ₁) = 1 ∧ 1 - ε < Real.cos (γ₂ * t - θ₂)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English body says the same thing as `Result`: for distinct γ₁, γ₂ and any θ₁, θ₂, ε, there is a t with cos(γ₁t−θ₁) = 1 exactly and cos(γ₂t−θ₂) > 1−ε. That is the same as saying the curve gets arbitrarily close to every point of the 2-torus, and the θ = π example (getting within ε of −2) is correct. The title's word "reach" overstates a little, since the second phase is only approximated, but the body is precise. The line about Ingham is commentary, not part of the claim.
- **From the wild part: no.** The proof only uses linear independence for two elements at a time, which just means γ₂/γ₁ is irrational. Given that, the result is the classical Kronecker/Dirichlet density of an irrational rotation on the circle, which is undergraduate material. In fact `Result` is *equivalent* to "every ratio of two distinct ordinates is irrational". The "Why the hypothesis is needed" section proves the converse itself, so `Result` is an exact restatement of a two-element special case of LI. The hard part of LI, independence among arbitrarily many ordinates (which is what Ingham's Mertens argument needs, via multidimensional Kronecker), is never used. The pairwise result also gives no control over the sums of many waves that matter for M(x)/√x, so calling it the "two-wave form of Ingham's step" is decoration. Pairwise irrationality of the ratios is still unproven, but it is much weaker than LI and gets only a trivial consequence here.
- **Novelty: known.** Using LI with Kronecker's theorem to control the phases of zero-waves is the standard method of Ingham (1942), Wintner, and Rubinstein–Sarnak. The two-dimensional case is the one-dimensional irrational-rotation density theorem, which is textbook material. Searching "ratio of zeta zero ordinates irrational linear independence conjecture Kronecker torus density pairwise" turned up only the general LI/Kronecker framework, with no separate result for this case, because it is immediate.
- **Verdict: not worth keeping.**

Sources:
- [Linear relations of zeroes of the zeta-function (arXiv 1209.3843)](https://ar5iv.labs.arxiv.org/html/1209.3843)
- [Effective LI conjecture (arXiv 2311.04860)](https://arxiv.org/pdf/2311.04860)
- [Martin, slides on LI and Kronecker (Toronto 2011)](https://personal.math.ubc.ca/~gerg/slides/Toronto-7Oct11.pdf)
