# A CPT-mirror Bang has an odd scale-factor expansion, zero entropy production at the Bang, and no other zero of the scale factor

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-an-odd-scale-factor-expansion-zero-ent-try2.lean](050-a-cpt-mirror-bang-has-an-odd-scale-factor-expansion-zero-ent-try2.lean)

## Result
Take any world that satisfies the hypothesis. Three things follow.

1. **Only odd powers in the scale factor.** Every even-order conformal-time derivative of the scale factor vanishes at the Bang: a(0) = a''(0) = a''''(0) = ... = 0. Wherever a(τ) has a Taylor expansion about the Bang, it contains only odd powers of τ. In particular the conformal acceleration a''(0) is zero. Through the conformal-time Friedmann equation this is the condition for a radiation-like (traceless) instant.
2. **No entropy production at the Bang.** Every odd-order derivative of the total entropy vanishes at the Bang. In particular dS/dτ = 0 at τ = 0, so entropy production momentarily stops there.
3. **The Bang is the only zero of the scale factor.** a(τ) = 0 exactly when τ = 0. There is no other crunch or degenerate moment, before or after the Bang.

None of this assumes that a or S is differentiable. Mathlib's `deriv` is total, so the vanishing statements hold for the derivative operator as Mathlib defines it.

## How it follows from the hypothesis
1. **General parity lemma.** Suppose f(-x) = ε f(x) for all x. Then the n-th derivative satisfies f⁽ⁿ⁾(-x) = ε(-1)ⁿ f⁽ⁿ⁾(x). The proof is by induction on n:
   - Write the induction hypothesis as an equality of functions and differentiate both sides at x.
   - `deriv_comp_neg` turns the left side into -f⁽ⁿ⁺¹⁾(-x).
   - `deriv_const_mul_field` turns the right side into ε(-1)ⁿ f⁽ⁿ⁺¹⁾(x).
   - Both rules hold unconditionally, so no smoothness is needed.
2. **Evaluate at the Bang.** At x = 0 with ε(-1)ⁿ = -1, the lemma gives f⁽ⁿ⁾(0) = -f⁽ⁿ⁾(0), so f⁽ⁿ⁾(0) = 0.
3. **Scale factor.** The hypothesis makes a odd, which is ε = -1. Taking n = 2k gives ε(-1)ⁿ = -1, so every even derivative of a vanishes at 0.
4. **Entropy.** The hypothesis makes S even, which is ε = 1. Taking n = 2k+1 gives ε(-1)ⁿ = -1, so every odd derivative of S vanishes at 0.
5. **Unique zero.** The World only constrains a after the Bang (a > 0 for τ > 0). Oddness carries this to the other side: a(τ) = -a(-τ) < 0 for τ < 0. So a(τ) = 0 forces τ = 0. Conversely, a(0) = 0 is the World's Bang condition.

## Why the hypothesis is needed
The World leaves a(τ) unconstrained for τ < 0, and it allows any entropy history that is monotone for τ ≥ 0.

The counterexample uses the ramp a(τ) = max(τ, 0). It is zero at the Bang and positive afterwards, so it satisfies every World axiom. But it vanishes at every τ < 0, so the third clause fails. With no reflection, a universe can sit frozen at zero size before the Bang.

The CPT reflection is what forces three things: the expansion has only odd powers, the scale factor before the Bang is the negative of its mirror image, and entropy is stationary at the Bang.

```lean
/-- Consequences of a CPT-mirror Bang for the expansion and for entropy:
* every even-order conformal-time derivative of the scale factor vanishes at the Bang
  (only odd powers of τ appear in its expansion; in particular a''(0) = 0),
* every odd-order derivative of the entropy vanishes at the Bang (dS/dτ = 0 there),
* the scale factor vanishes only at the Bang. -/
def Result (w : World) : Prop :=
  (∀ k : ℕ, iteratedDeriv (2 * k) w.a 0 = 0) ∧
  (∀ k : ℕ, iteratedDeriv (2 * k + 1) w.entropy 0 = 0) ∧
  (∀ τ : ℝ, w.a τ = 0 ↔ τ = 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO).** The three Lean clauses do appear in the English. But the English adds claims that Result does not contain:
  - "Through the conformal-time Friedmann equation this is the condition for a radiation-like (traceless) instant." No Friedmann equation, stress tensor or trace appears anywhere in World or Result.
  - "Entropy production momentarily stops there." This is a physical reading of a Mathlib `deriv` value. Because `deriv` is total, it also returns 0 when S is not differentiable at 0 (for example a kink like |τ|). In that case the clause says nothing about entropy production. The English half-admits this ("none of this assumes differentiability") and then draws physical conclusions anyway.
  - "Only odd powers in the Taylor expansion" and "no degenerate moment" go slightly beyond the literal statements.
  - The "Why the hypothesis is needed" section uses a ramp counterexample, while the Lean `notAlways` uses |τ|. This is harmless but inconsistent.
- **FROM_WILD (NO).** Each clause depends only on two parity conditions, a(−τ) = −a(τ) and S(−τ) = S(τ):
  - An odd function has even derivatives that vanish at 0, and an even function has odd derivatives that vanish at 0. That is textbook calculus.
  - "Unique zero" is oddness combined with the World axiom a > 0 for τ > 0.
  - The actually wild content goes unused: the antimatter/C-conjugation density clause (`conj`), helicity, baryon and lepton number, neutrinos, and dark matter. The CPT-mirror cosmology enters only as "a is odd, S is even". The Result is a restatement of the hypothesis's parity assumptions with a standard lemma applied.
  - None of the advertised predictions are touched: the 4.8×10⁸ GeV right-handed-neutrino dark matter, or the neutrino-sector predictions.
- **NOVELTY (KNOWN).** Boyle–Finn–Turok (arXiv:1803.08928) state explicitly that their Eq. (1) implies a(−τ) = −a(τ), with a ∝ τ near the bang (radiation era). Clauses 1 and 3 are immediate corollaries of that statement, and the derivative-parity lemma is standard. The even entropy profile is the usual "arrow of time points away from the bang" picture in their papers.
- **Verdict:** not worth keeping. It is a trivial parity corollary and is decorated with physics the formalisation does not support.

Search: "Boyle Finn Turok CPT-symmetric universe scale factor odd function conformal time".

Sources:
- [CPT-Symmetric Universe (arXiv:1803.08928)](https://arxiv.org/pdf/1803.08928)
- [Two-Sheeted Universe, Analyticity and the Arrow of Time (arXiv:2109.06204)](https://arxiv.org/pdf/2109.06204)
- [Comment to the CPT-symmetric Universe (arXiv:1902.07584)](https://arxiv.org/pdf/1902.07584)
- [CPT Symmetry in Projective de Sitter Universes (arXiv:2002.07550)](https://arxiv.org/pdf/2002.07550)
- [arXiv:1803.08930](https://arxiv.org/pdf/1803.08930v1)
- [Turok slides, Edinburgh](https://indico.ph.ed.ac.uk/event/277/contributions/3103/attachments/1605/2467/TriangularTurokSlides.pdf)
