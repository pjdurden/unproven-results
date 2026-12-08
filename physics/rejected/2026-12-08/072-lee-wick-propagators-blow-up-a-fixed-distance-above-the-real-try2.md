# Lee-Wick propagators blow up a fixed distance above the real energy axis, which no causal propagator can do

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [072-lee-wick-propagators-blow-up-a-fixed-distance-above-the-real-try2.lean](072-lee-wick-propagators-blow-up-a-fixed-distance-above-the-real-try2.lean)

## Result
For every species, the energy-plane propagator `D(E)` is unbounded on a half-plane `Im E ≥ δ` for some `δ > 0`. That half-plane lies a fixed distance above the real axis.

This is what acausality looks like analytically. Ordinary poles lie on or below the real axis, so they can only make `D` large near that axis. The proof shows that if every extra pole of a species has `Im pos ≤ 0`, its propagator satisfies

  `‖D(E)‖ ≤ (1 + Σ_q |r_q|) / δ` for all `E` with `Im E ≥ δ`.

So it is bounded on every such half-plane. The Result therefore fails for every causal world, not just for one example.

## How it follows from the hypothesis
1. For species `i`, the Hypothesis gives a partner `q` with `Im q.pos > 0` and `PoleAt (D_i) q.pos`.
2. Set `δ = Im q.pos / 2 > 0`. Take any bound `B`. Applying `PoleAt` with radius `ε = δ` gives a point `z` with `‖z - q.pos‖ < δ` and `‖D_i(z)‖ > B`.
3. The lemma `im_close` gives `|Im z - Im q.pos| ≤ ‖z - q.pos‖ < Im q.pos / 2`. So `Im z > δ`, which puts `z` in the half-plane. Since `B` was arbitrary, `D_i` is unbounded there.

## Why the hypothesis is needed
1. `term_bound`: take a pole at `p` with `Im p ≤ 0` and a point `E` with `Im E ≥ δ`. Then `‖E - p‖ ≥ Im E - Im p ≥ δ`, so `‖r/(E-p)‖ ≤ |r|/δ`.
2. `list_bound`: induction on the list of poles, using the triangle inequality, bounds the sum over extra poles by `Σ|r_q| / δ`.
3. `causal_bounded`: the light pole is real, so step 1 applies to it too. Adding the bounds gives `‖D_i(E)‖ ≤ (1 + Σ|r_q|)/δ` on `Im E ≥ δ`, which contradicts unboundedness.
4. `causal_not_result`: no world whose poles all lie in the closed lower half-plane satisfies the Result. `needs` applies this to `plainWorld`, which has no extra poles.

So the Result holds only because some pole sits in the upper half-plane, which is the "effects precede causes" part of the hypothesis. UV finiteness, the wrong sign and the heavier mass play no role.

```lean
/-- `f` is unbounded on the half-plane `Im E ≥ δ`. -/
def UnboundedAbove (f : ℂ → ℂ) (δ : ℝ) : Prop :=
  ∀ B : ℝ, ∃ E : ℂ, δ ≤ E.im ∧ B < ‖f E‖

/-- Every species' energy-plane propagator blows up on some half-plane lying a fixed
positive distance above the real energy axis. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ δ : ℝ, 0 < δ ∧ UnboundedAbove (energyPropagator w i) δ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English headline says Lee-Wick propagators blow up a fixed distance above the axis, "which no causal propagator can do." Result only says that each species' `energyPropagator` is unbounded on some half-plane `Im E ≥ δ`. The "no causal propagator" part is not in Result. It comes from a separate lemma (`causal_not_result`), and that lemma only covers this toy class: finite sums of simple poles with no polynomial or contact terms. As a general statement it is false. A retarded response can be analytic in the upper half-plane and still unbounded on `Im E ≥ δ` because it grows as |E| → ∞. Contact or subtraction terms do this, for example D(E) = E or a once-subtracted dispersion relation. Result's `UnboundedAbove` lets E run off to infinity, so it does not separate "has an upper-half-plane pole" from "grows at infinity." The English therefore claims more than Result says.

**FROM_WILD.** The Hypothesis already contains `0 < q.pos.im ∧ PoleAt (energyPropagator w i) q.pos`. That is a literal statement that the propagator is unbounded near a point strictly in the upper half-plane. Result just restates it with the neighbourhood replaced by the half-plane `Im E ≥ Im q.pos / 2`. The derivation is one step: pick ε = δ and use |Im z − Im q.pos| ≤ |z − q.pos|. The proof does use the wild part, but it is close to a restatement or weakening of it. As the write-up admits, the substantive Lee-Wick content (wrong-sign residue, heavier mass, UV finiteness, the hierarchy argument) plays no role. The converse direction, that causal worlds are bounded, is a textbook estimate (|r/(E−p)| ≤ |r|/δ) that holds only inside the model's own pole-only assumptions.

**NOVELTY.** It is standard that Lee-Wick complex-conjugate pole pairs put a pole on the physical sheet in the upper half energy plane, and that this is the analytic sign of microscopic acausality. This goes back to Lee-Wick, Coleman, and Cutkosky–Landshoff–Olive–Polkinghorne. The modern papers below discuss it explicitly. "Retarded ⇔ analytic in the upper half-plane" is Titchmarsh/Kramers–Kronig. There is nothing new here.

Verdict: not worth keeping. It is a near-tautological repackaging of the hypothesis, and its English gloss overclaims.

Sources:
- [Grinstein, O'Connell, Wise 2007](https://arxiv.org/abs/0704.1845)
- [Grinstein, O'Connell, Wise ,  Causality as an emergent macroscopic phenomenon: the Lee-Wick O(N) model](https://arxiv.org/pdf/0805.2156)
- [Espinosa, Grinstein et al. ,  Unitarity, Lorentz invariance and causality in Lee-Wick theories](https://arxiv.org/pdf/0810.1928)
- [Donoghue, Menezes ,  Massive poles in Lee-Wick quantum field theory](https://arxiv.org/pdf/1812.03603)
- [Kubo, Kugo ,  Ghost problems from Pauli-Villars to fourth-order gravity](https://arxiv.org/pdf/2004.00376)
- [Platania ,  Causality, unitarity and stability in quantum gravity](https://arxiv.org/pdf/2206.04072)
- [arXiv 2501.04097 (ghost propagator complex poles on the first sheet)](https://arxiv.org/html/2501.04097v1)
