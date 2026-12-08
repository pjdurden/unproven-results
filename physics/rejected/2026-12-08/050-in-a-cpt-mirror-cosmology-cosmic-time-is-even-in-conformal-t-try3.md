# In a CPT-mirror cosmology, cosmic time is even in conformal time, never negative, and runs backward before the Bang

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-cosmology-cosmic-time-is-even-in-conformal-t-try3.lean](050-in-a-cpt-mirror-cosmology-cosmic-time-is-even-in-conformal-t-try3.lean)

## Result
Define the cosmic (proper) time of comoving observers as t(τ) = ∫₀^τ a(σ) dσ. This is the standard FLRW relation dt = a dτ. Assume the universe and its pre-Bang partner form a CPT-mirror pair. Then:

1. **Equal clock readings at mirrored times.** t(−τ) = t(τ) for every conformal time τ. A comoving clock at a pre-Bang event reads the same proper time as one at the mirrored post-Bang event. So cosmic time is two-to-one and cannot serve as a global time coordinate across the Bang.
2. **Cosmic time is never negative.** t(τ) ≥ 0 for all τ, with t(0) = 0. On both sides, the Bang is the earliest cosmic time. This needs no regularity of a at all.
3. **The pre-Bang branch runs backward.** If a is continuous, t is strictly increasing for τ ≥ 0 and strictly decreasing for τ ≤ 0. Before the Bang, proper time decreases as conformal time increases, so that branch is time-reversed relative to ours.

The time reversal here comes from the geometry, the scale-factor clause alone. It is not put in through the entropy stipulation.

## How it follows from the hypothesis
1. The scale-factor clause a(−σ) = −a(σ) can be rewritten as a(σ) = −a(−σ) for every σ.
2. Then ∫₀^{−τ} a = ∫₀^{−τ} −a(−σ) dσ = −∫₀^{−τ} a(−σ) dσ. The change of variables σ ↦ −σ turns this into −∫_τ^0 a. Reversing the orientation gives ∫₀^τ a. So t is even. Neither the substitution nor the orientation swap needs integrability.
3. For τ ≥ 0, the integrand is nonnegative on [0, τ], because a(0) = 0 and a > 0 after the Bang. So t(τ) ≥ 0. For τ < 0, step 2 gives t(τ) = t(−τ) ≥ 0.
4. Now assume a is continuous, and take 0 ≤ x < y. Then t(y) − t(x) = ∫_x^y a, by additivity over adjacent intervals. This integral is strictly positive because a > 0 on (x, y). So t is strictly increasing on [0, ∞).
5. Take x < y ≤ 0. Then 0 ≤ −y < −x, so by step 4 t(−y) < t(−x). By step 2 this says t(y) < t(x). So t is strictly decreasing on (−∞, 0].

## Why the hypothesis is needed
Take a world identical to the toy models except that a(τ) = τ². This scale factor vanishes at the Bang and is positive after it, so it is a legitimate World. Its geometry is mirror-even (a bounce) rather than CPT-odd. Here t(−1) = ∫₀^{−1} σ² dσ = −1/3 < 0, so clause 2 of the Result fails. Without the reflection a(−τ) = −a(τ), nothing stops cosmic time from continuing into negative values through the Bang.

```lean
/-- cosmic (proper) time of comoving observers, measured from the Bang: dt = a dτ -/
def cosmicTime (w : World) (τ : ℝ) : ℝ := ∫ σ in (0:ℝ)..τ, w.a σ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, cosmicTime w (-τ) = cosmicTime w τ) ∧
  (∀ τ : ℝ, 0 ≤ cosmicTime w τ) ∧
  (Continuous w.a →
    StrictAntiOn (cosmicTime w) (Set.Iic 0) ∧ StrictMonoOn (cosmicTime w) (Set.Ici 0))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The three formal clauses match: t is even, t ≥ 0, and if a is continuous, t strictly decreases on (−∞,0] and strictly increases on [0,∞). The English adds things the Lean doesn't say:
  - "Cannot serve as a global time coordinate" is an interpretation. Two-to-one follows anyway once a is continuous, but it isn't stated.
  - "The pre-Bang branch runs backward / is time-reversed relative to ours" is physics. Formally it is only monotonicity of an integral.
  - "t(0)=0" is trivial but isn't in Result.
  - The claim that time reversal "comes from the geometry" is presented as a physical finding. It is really just a statement about which hypothesis clause the proof uses.
  
  A hostile reading says the English oversells.
- **FROM_WILD.** Only the first clause of the hypothesis is used: a(−τ) = −a(τ). The C/density clause and the entropy clause play no part. In BFT, the odd scale factor is a stated input (it is a ∝ τ in the radiation era, continued analytically), not the bold CPT content. Given that input, the Result is first-year calculus: the integral from 0 of an odd function is even, and it is ≥ 0 because a > 0 for τ > 0. Monotonicity then follows from continuity and positivity. That is known mathematics applied to one restated piece of the hypothesis. Nothing touches antimatter, the CPT state, the 4.8e8 GeV right-handed neutrino, or any testable consequence. The "why needed" example with a = τ² only shows that oddness is used, not that the wild part is.
- **NOVELTY.** BFT (PRL 2018) states a(−τ) = −a(τ) with a ∝ τ near the bang. With the standard radiation-era a ∝ t^{1/2}, that gives t ∝ τ², which is even, nonnegative, and decreasing for τ < 0. That is the Result's content in closed form. I found no source that states t ∝ τ² verbatim; I derived it by combining the two standard relations. It is still textbook-level and implicit in the literature. The two-sheeted picture, where the pre-Bang sheet is reached by an isometry with reversed time, is in Boyle–Turok, arXiv:2109.06204.
- **Verdict.** Not worth keeping. The Result is decorative calculus on the modelling input (an odd scale factor), and the English adds interpretation beyond what Lean proves.

Sources:
- [arXiv:1803.08928 / BFT CPT-symmetric universe](https://arxiv.org/abs/1803.08928)
- [Two-Sheeted Universe, Analyticity and the Arrow of Time (arXiv:2109.06204)](https://arxiv.org/pdf/2109.06204)
- [Comment to the CPT-symmetric Universe (arXiv:1902.07584)](https://arxiv.org/pdf/1902.07584)
- [CPT Symmetry in Projective de Sitter Universes (arXiv:2002.07550)](https://arxiv.org/pdf/2002.07550)
- [Turok lecture exercises (CERN Indico)](https://indico.cern.ch/event/1378334/contributions/6055584/attachments/2941617/5168374/TurokExercises2.pdf)
