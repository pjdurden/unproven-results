# A CPT-mirror Bang leaves only odd powers in the scale factor's Taylor series and stops entropy production at the Bang

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-leaves-only-odd-powers-in-the-scale-factor-try2.lean](050-a-cpt-mirror-bang-leaves-only-odd-powers-in-the-scale-factor-try2.lean)

## Result
Take any world that satisfies the hypothesis. Three things hold, with no smoothness assumption on a or S:

1. **Even derivatives of a vanish at the Bang.** For every k, the 2k-th conformal-time derivative of the scale factor at τ = 0 is zero. So if a has a Taylor expansion at the Bang, it contains only odd powers: a(τ) = a₁τ + a₃τ³ + ... In particular the conformal acceleration a''(0) is zero. A matter-dominated Bang, where a is proportional to τ² near 0 and a''(0) is not zero, cannot be a CPT mirror.
2. **Odd derivatives of entropy vanish at the Bang.** For every k, the (2k+1)-th derivative of the total entropy at τ = 0 is zero. The first-order rate of entropy production, S'(0), is zero, and so is every odd-order rate after it.
3. **The scale factor is negative before the Bang.** a(τ) < 0 for every τ < 0. So τ = 0 is the only zero of a. The pre-Bang branch is a sign-reversed continuation of our expansion, not a bounce.

These hold for Mathlib's `iteratedDeriv`, which is defined everywhere. If a or S fails to be differentiable somewhere, the statements still hold.

## How it follows from the hypothesis
1. **One derivative step.** Suppose f(-x) = c·f(x) for all x. Differentiate f(-x) with the chain rule for negation (`deriv_comp_neg`), and differentiate c·f(x) with the constant-factor rule. This gives f'(-x) = -c·f'(x). Mathlib's `deriv` is 0 wherever f is not differentiable, so the step holds without any smoothness assumption.
2. **All derivatives, by induction.** Apply step 1 to the n-th derivative each time. The result is f⁽ⁿ⁾(-x) = (-1)ⁿ·c·f⁽ⁿ⁾(x) for every n.
3. **Scale factor.** The first clause of the hypothesis says a is odd, so c = -1. At x = 0 with n = 2k this reads a⁽²ᵏ⁾(0) = -a⁽²ᵏ⁾(0), so a⁽²ᵏ⁾(0) = 0.
4. **Entropy.** The third clause says S is even, so c = 1. At x = 0 with n = 2k+1 this reads S⁽²ᵏ⁺¹⁾(0) = -S⁽²ᵏ⁺¹⁾(0), so S⁽²ᵏ⁺¹⁾(0) = 0.
5. **Sign of a.** For τ < 0, the World's positivity gives a(-τ) > 0. Oddness gives a(τ) = -a(-τ), which is negative.

## Why the hypothesis is needed
The World only requires a(0) = 0 and a > 0 after the Bang. It puts no condition on a before the Bang and no symmetry on its derivatives. The bouncing world wBounce has a(τ) = |τ|, which is positive at τ = -1, so clause 3 fails. A matter-like world with a(τ) = τ² also meets every World condition, but its a''(0) = 2 breaks clause 1. Likewise, the second law alone allows any slope S'(0) ≥ 0. What forces these Taylor-parity constraints is the mirror structure: the odd scale factor and the even entropy across the Bang.

```lean
/-- Taylor parity at the Bang: every even-order conformal-time derivative of the scale factor
vanishes there (only odd powers survive, so a''(0) = 0 and a matter-like a ∝ τ² Bang is
excluded); every odd-order derivative of the total entropy vanishes there (no first-order
entropy production at the Bang); and the scale factor is strictly negative before the Bang,
so the Bang is its only zero. -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, iteratedDeriv (2 * k) w.a 0 = 0) ∧
  (∀ k : ℕ, iteratedDeriv (2 * k + 1) w.entropy 0 = 0) ∧
  (∀ τ : ℝ, τ < 0 → w.a τ < 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH: NO.** The English says more than `Result` proves, in two places:
- **Matter-dominated Bang.** The English says a matter-dominated Bang (a ∝ τ²) "cannot be a CPT mirror". In Lean it can. Take a(τ) = τ|τ|. It is odd and positive for τ > 0, and it behaves like τ² after the Bang, so it satisfies `Hypothesis`. Its first derivative is 2|τ|, which has no derivative at 0. Mathlib's `deriv` returns 0 there by convention, so `iteratedDeriv 2 a 0 = 0` and clause 1 holds. A matter-like Bang is therefore consistent with both `Hypothesis` and `Result`. All the theorem rules out is a matter-like a that is smooth at 0. The English also invites this misreading when it stresses that the result needs "no smoothness assumption": that only works because derivatives that don't exist are reported as 0.
- **"Stops entropy production at the Bang."** An entropy that grows away from the Bang in both directions, like S = |τ|, is the hypothesis's own picture. It has a kink at 0, so S′(0) = 0 only by the same convention. Reading that as "no first-order entropy production" is a physical claim the theorem doesn't support.
- **Clause 3 is accurate.** The claim that a < 0 before the Bang, so τ = 0 is its only zero, matches the Lean.

**FROM_WILD: NO.** Each clause is a standard calculus fact applied to symmetries that `Hypothesis` simply assumes:
- An odd function has zero even-order derivatives at 0.
- An even function has zero odd-order derivatives at 0.
- An odd function that is positive for τ > 0 is negative for τ < 0.

The CPT/antimatter part of the hypothesis (`density s (-τ) = density (conj s) τ`) is never used. The Lean `Hypothesis` is also only a reflection-symmetry ansatz. It contains nothing from the paper's actual content: the CPT-invariant vacuum, the right-handed neutrino dark matter, or the 4.8e8 GeV mass. So `Result` is a restatement of "a is odd, S is even", not a consequence of the wild part.

**NOVELTY: KNOWN.** Boyle–Finn–Turok's PRL (arXiv:1803.08928) states that the CPT condition implies the scale factor is odd, a(−τ) = −a(τ), with a ∝ τ near the Bang (radiation era). Excluding a smooth matter-like τ² Bang follows from that directly. Volovik and later comments discuss the sign change of a across the Bang. Boyle & Turok's two-sheeted picture (a > 0 and a < 0 sheets) covers clause 3. Searches: the arXiv abstract page for 1803.08928, and a web search for "Boyle Finn Turok CPT-symmetric universe scale factor odd conformal time".

**Verdict: not worth keeping.** The math is trivial, the physics is already in the source paper, and the English summary overstates what the theorem proves.

Sources:
- [arXiv:1803.08928 (Boyle, Finn, Turok, CPT-Symmetric Universe)](https://arxiv.org/abs/1803.08928)
- [arXiv:2109.06204 (Two-Sheeted Universe, Analyticity and the Arrow of Time)](https://arxiv.org/pdf/2109.06204)
- [arXiv:2002.07550 (CPT Symmetry in Projective de Sitter Universes)](https://arxiv.org/pdf/2002.07550)
- [arXiv:1902.07584 (Comment to the CPT-symmetric Universe)](https://arxiv.org/pdf/1902.07584)
- [arXiv:1803.08930](https://arxiv.org/pdf/1803.08930v1)
