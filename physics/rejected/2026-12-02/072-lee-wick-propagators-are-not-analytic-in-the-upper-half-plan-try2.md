# Lee-Wick propagators are not analytic in the upper half-plane and contain a mode that grows exponentially forward in time

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [072-lee-wick-propagators-are-not-analytic-in-the-upper-half-plan-try2.lean](072-lee-wick-propagators-are-not-analytic-in-the-upper-half-plan-try2.lean)

## Result
Take any world that satisfies the Lee-Wick hypothesis. For every species `i`, the full energy-plane propagator `energyPropagator w i` fails the Titchmarsh causality test: it is not complex-differentiable on the open upper half-plane `{E | Im E > 0}`. This is a statement about the whole propagator, including the light pole and every other extra pole, so no other pole can cancel the failure.

Also, every species has an extra pole with width `Γ > 0` whose time-domain amplitude `e^{-i E₀ t}` has modulus exactly `e^{Γ t / 2}` for every real `t`. So the theory cannot have both of the following:
- If this mode is treated as retarded (supported at `t > 0`), it grows exponentially at rate `Γ/2`.
- If it decays, it must be supported at `t < 0`, so its decay products appear before their source.

## How it follows from the hypothesis
1. For species `i`, the hypothesis gives an extra pole `q` with `0 < q.width`, `0 < Im q.pos` and `PoleAt (energyPropagator w i) q.pos`.
2. The set `{E | 0 < Im E}` is open and contains `q.pos`. So if the propagator were complex-differentiable on that set, it would be differentiable at `q.pos`, and so continuous there.
3. Take `ε = 1` in the definition of continuity. This gives some `δ > 0` with `‖f z - f(q.pos)‖ < 1` whenever `‖z - q.pos‖ < δ`.
4. Apply `PoleAt` with bound `B = ‖f(q.pos)‖ + 1` and radius `δ`. It gives a point `z` within `δ` of `q.pos` where `‖f z‖ > ‖f(q.pos)‖ + 1`. By the reverse triangle inequality this contradicts step 3. So the propagator is not analytic on the upper half-plane.
5. For the growth claim, `pole_im` says `|Im q.pos| = Γ/2`. The wild sign `Im q.pos > 0` lets us drop the absolute value, so `Im q.pos = Γ/2`.
6. We have `‖exp z‖ = exp(Re z)` and `Re(-i · q.pos · t) = Im(q.pos) · t = (Γ/2) t`. Together these give the exact growth law.

## Why the hypothesis is needed
The key input is the wild part: a genuine singularity in the upper half-plane. The finiteness conditions are never used.

An ordinary world shows that the result can fail. In `plainWorld` (one species, no partner) the propagator is `1/(E - 1)`. This function is analytic on all of `Im E > 0`: there `E - 1` has imaginary part `Im E > 0`, so it is never zero. That world passes the causality test, so `Result` fails for it.

The growth part also depends on the sign of `Im q.pos`. If the same pole sat at `M - iΓ/2`, like an ordinary resonance, the modulus would be `e^{-Γ t/2}`, which decays.

```lean
/-- Titchmarsh causality criterion: a response function is causal (retarded) iff it is
complex-differentiable on the open upper half energy plane. -/
def CausalResponse (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {E : ℂ | 0 < E.im}

/-- Every species' full propagator violates the causality criterion, and every species carries
an unstable pole whose time-domain amplitude `e^{-i E₀ t}` grows exactly like `e^{Γ t / 2}`. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ¬ CausalResponse (energyPropagator w i) ∧
    ∃ q ∈ w.extraPoles i, 0 < q.width ∧
      ∀ t : ℝ, ‖Complex.exp (-Complex.I * q.pos * (t : ℂ))‖ = Real.exp (q.width / 2 * t)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The title line matches Result: the propagator is not analytic on the upper half-plane and has a mode with |e^{-iE₀t}| = e^{Γt/2}. The English goes further than that in two places.
- It concludes that "the theory cannot have both" a retarded, decaying mode and causal behaviour, and that decay products would therefore "appear before their source". Result says nothing about time-domain support, Fourier transforms, retarded vs. advanced prescriptions or decay products. It only states a modulus identity for exp(-i·pos·t). That trade-off is interpretation added on top, and Lean never checked it.
- "Grows exponentially forward in time" is fair. But Result is an identity for every real t, which includes decay for t < 0. The headline describes only half of it.

Because of the overclaim, I'm answering NO.

**FROM_WILD.** Result is a restatement of the hypothesis plus standard maths.
- **Part 1.** The hypothesis already says `PoleAt (energyPropagator w i) q.pos` with `0 < q.pos.im`: the propagator is unbounded near a point in the open upper half-plane. "Not differentiable on the upper half-plane" then follows from the textbook fact that differentiable implies continuous implies locally bounded. That is the hypothesis's acausality clause with "unbounded" changed to "not holomorphic", not a derived consequence.
- **Part 2.** |exp(z)| = exp(Re z) is standard. Im pos = Γ/2 comes from the modelling assumption `pole_im` plus the hypothesised sign `0 < pos.im`, which is again stated directly in the hypothesis. The `0 < width` conjunct is copied over unchanged.
- **Unused parts.** By the author's own admission, the finiteness clauses (`PairUVFinite`, `UVFinite`), the wrong-sign residue and the heaviness are never used. Those are the substantive physics of Lee–Wick. Only the clause that puts acausality in by hand is used, and it is used trivially.
- **The plainWorld counterexample.** It only shows the hypothesis is non-vacuous. It does not show the implication has any content.

**NOVELTY.** This is textbook Lee–Wick material. The conjugate pair of poles at m² ± iγ, the exponentially growing modes, removing them with a future boundary condition, and the resulting microscopic acausality where decay products appear before the parent are all stated in Grinstein, O'Connell & Wise (2007) itself. They also appear in Lee–Wick (1969), Coleman's work and later papers. Titchmarsh's link between analyticity in the upper half-plane and causality is standard as well.

Search: "Lee-Wick complex conjugate poles upper half plane acausality exponentially growing modes"
- [The Lee-Wick Standard Model, arXiv:0704.1845](https://arxiv.org/pdf/0704.1845): growing modes excluded by a future boundary condition; acausal, with decay products appearing before the parent.
- [Causality as an emergent macroscopic phenomenon: the Lee-Wick O(N) model, arXiv:0805.2156](https://arxiv.org/pdf/0805.2156)
- [Massive poles in Lee-Wick quantum field theory, arXiv:1812.03603](https://arxiv.org/pdf/1812.03603): complex-conjugate pole pair.
- [Renormalization group in super-renormalizable quantum gravity, arXiv:1704.03988](https://arxiv.org/pdf/1704.03988): exponentially growing terms subtracted out.
- [Causality, unitarity and stability in quantum gravity: a non-perturbative perspective, arXiv:2206.04072](https://arxiv.org/pdf/2206.04072): complex-conjugate poles imply acausality or instability.

**Verdict:** not worth keeping. It's a tautological repackaging of the hypothesis's acausality clause, the English overclaims, and the content is well known.
