# A Lee–Wick partner mode has unit strength and grows as e^{Γt/2}

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [072-a-lee-wick-partner-mode-has-unit-strength-and-grows-as-e-t-2-try2.lean](072-a-lee-wick-partner-mode-has-unit-strength-and-grows-as-e-t-2-try2.lean)

## Result
For every species there is a partner pole, heavier than the light state and with positive width Γ, whose time-domain mode `r · e^{-i E₀ t}` has magnitude exactly `e^{Γ t/2}` at every real time t. The amplitude is exactly 1 at t = 0. It dies away exponentially as t goes to the past and blows up exponentially as t goes to the future. So the only way it can enter a bounded response is as a precursor: a signal of unit strength that rises over a time of order 2/Γ before its source. The ordinary retarded behaviour, decay after the source, is the opposite of this.

## How it follows from the hypothesis
1. Take the partner pole `q` that the hypothesis supplies for species `i`. It is heavier than the light pole and has `Γ = width > 0`.
2. Lemma `tend_frac`: as p → ∞, `p/(p+a) → 1`, because `p/(p+a) = 1 − a/(p+a)` and `a/(p+a) → 0`.
3. Lemma `pair_limit`: `p · D_pair(p) = p/(p+m²) + r·p/(p+M²)`, so it tends to `1 + r`.
4. The hypothesis says the partner alone cancels the light pole (`PairUVFinite`), so that limit is 0. Limits are unique, so `1 + r = 0` and the residue is exactly `r = −1`.
5. The hypothesis puts the pole in the upper half-plane (`0 < Im pos`). Together with `|Im pos| = Γ/2` this gives `Im pos = +Γ/2`. This is the step where the acausal side of the claim is used.
6. Lemma `mode_norm`: `‖r e^{-i E₀ t}‖ = |r| · e^{(Im E₀) t}`, since `Re(−i E₀ t) = (Im E₀) t`.
7. Put in `r = −1` and `Im E₀ = Γ/2`. This gives `‖mode(t)‖ = e^{Γ t/2}` for all real t.

## Why the hypothesis is needed
Take an ordinary causal world. It has a heavier partner with residue −1, mass 2 and width 1, and every modelling assumption holds, but the pole sits at the usual resonance position `2 − i/2`. Its only extra mode has magnitude `e^{−t/2}`. At t = 1 that equals `e^{−1/2}`, not `e^{1/2}`, so Result fails. The upper-half-plane placement, which is the "effects before causes" part of the claim, is what flips the growth direction. Finiteness is what fixes the strength at exactly 1.

```lean
/-- Every species has a heavier, unstable partner pole whose time-domain mode
`r · e^{-i E₀ t}` has magnitude exactly `e^{Γ t / 2}`: unit strength at `t = 0`,
exponentially small in the past and exponentially growing toward the future. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i, w.lightMass i < q.mass ∧ 0 < q.width ∧
    ∀ t : ℝ, ‖(q.residue : ℂ) * Complex.exp (-Complex.I * q.pos * (t : ℂ))‖
      = Real.exp (q.width * t / 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**1. MATCH: NO.** The first part of the English matches `Result`. For each species it gives a heavier partner with Γ > 0 and |mode(t)| = e^{Γt/2} for every real t, which equals 1 at t = 0, shrinks toward the past and grows toward the future. The English then goes further. It says "the only way it can enter a bounded response is as a precursor… that rises over a time of order 2/Γ before its source." `Result` does not state that. It says nothing about bounded responses, boundary conditions, source timing or support at t < 0; it only gives the size of one complex exponential. So the English claims more than `Result`, which fails the "no more" test. The name "Lee–Wick partner" also suggests a wrong-sign (negative-residue) pole, and `Result` drops that condition. A pole with residue +1 would satisfy it just as well.

**2. FROM_WILD: NO.** The proof has three steps:
- (a) `PairUVFinite` forces 1 + r = 0. This is just matching the leading 1/p² terms of two simple fractions, and it only uses |r| = 1.
- (b) The hypothesis's own condition `0 < q.pos.im`, together with the modelling condition |Im pos| = Γ/2, gives Im pos = Γ/2.
- (c) |e^{-iE₀t}| = e^{(Im E₀)t} is a standard fact about complex exponentials.

So `Result` is a restatement of the acausal assumption (pole in the upper half-plane) passed through the definition of the exponential. The "why the hypothesis is needed" counterexample only shows that flipping the sign of Im flips the sign of the exponent, which is how the assumption was written. The finiteness part is used only to set the prefactor to 1, which is cosmetic. Nothing here is a consequence of Lee–Wick physics that the hypothesis didn't already assume. In particular there is no loop-level finiteness, no Higgs mass, no unitarity, and no macroscopic causality.

**3. NOVELTY: KNOWN.** Textbook Lee–Wick / Coleman material. A pole in the upper half-plane gives a mode that grows exponentially as e^{Γt/2}. The Lee–Wick prescription removes it with a future boundary condition, which produces acausal precursors on a timescale of 1/Γ before the source. One search ("Lee-Wick partner pole upper half plane exponentially growing mode acausal precursor") turned up:
- [Grinstein, O'Connell, Wise, The Lee-Wick Standard Model, arXiv:0704.1845](https://arxiv.org/pdf/0704.1845): growing modes are removed by a future boundary condition, which causes the acausality.
- [Grinstein, O'Connell, Wise, Causality as an emergent macroscopic phenomenon: The Lee-Wick O(N) model, arXiv:0805.2156](https://arxiv.org/pdf/0805.2156): acausal effects come from poles in the upper half-plane, decay exponentially, and appear on the scale of the inverse width.
- [Lee-Wick Theories at High Temperature, arXiv:0902.1585](https://arxiv.org/pdf/0902.1585)
- [Donoghue & Menezes, arXiv:1812.03603](https://arxiv.org/abs/1812.03603v2): the complex-conjugate pole structure.

Verdict: don't keep it. It restates the hypothesis's acausality assumption with a standard identity, and the English adds a precursor claim that the formal `Result` doesn't contain.
