# A Lee-Wick response shows no jump at the kick and is never silent in any interval before it

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [072-a-lee-wick-response-shows-no-jump-at-the-kick-and-is-never-s-try1.lean](072-a-lee-wick-response-shows-no-jump-at-the-kick-and-is-never-s-try1.lean)

## Result

Kick a particle species at time `t = 0` and record its response amplitude `G(t)`. This is the time-domain form of the pole propagator. Poles on or below the real energy axis contribute for `t ≥ 0`, and poles above it contribute for `t < 0`.

In every Lee-Wick world, for every species:

1. **The kick leaves no jump.** `G` is continuous on the whole time line, including `t = 0`. The amplitude just before the kick equals the amplitude just after it. An ordinary stable particle instead jumps from `0` to `-i` at the kick.
2. **There is no silence before the kick.** Every open time interval before the kick, however short and however far in the past, contains a moment when `G` is nonzero. The early signal has no starting time and no quiet gap, whatever other poles are present.

So the acausal signal is not a burst confined to a short time before the cause. It has no onset, and it joins the later response without a step.

## How it follows from the hypothesis

1. Each term satisfies `p² · r/(p² + M²) → r`. Hence `p² · D(p²)` tends to `1 + Σ r_q`, the sum of all residues (`tend_pole`, `tend_list`).
2. UV finiteness says this limit is `0`, so `1 + Σ r_q = 0` (`residue_sum`).
3. The jump of `G` at `t = 0` is `-i(1 + Σ r_q)`, combining poles from both half-planes. By step 2 it vanishes, so `G` is continuous (`split_zero`, `response_cont`).
4. For the second claim, suppose `G` vanishes on some open interval before the kick. Group the poles by position, adding the residues of coincident poles (`regroup`). The early signal becomes a finite sum of exponentials `c(z) e^{-izt}` with distinct `z` in the upper half-plane.
5. Such a sum can vanish on an open interval only if every `c(z)` is zero. The proof is by induction: differentiating and subtracting a multiple of the original sum removes one exponential (`indep`).
6. So the total residue at the partner's position is zero. The energy propagator is then continuous there, hence bounded nearby (`no_pole`).
7. This contradicts the hypothesis that the propagator is singular at the partner's upper half-plane position (`loud`).

## Why the hypothesis is needed

In a world with one ordinary particle and no partner, the response is zero at all times before the kick, so the second claim fails. This is proved as `needs`. That response also jumps at the kick, because its only residue is `+1`.

The two parts use different pieces of the wild claim. The absence of a jump uses the cancellation of residues. The absence of silence uses the true singularity in the upper half-plane. The second part must also exclude the case where other poles cancel the partner's early signal, since the model allows any number of extra poles.

```lean
/-- Time-domain amplitude carried by one pole: `r · e^{-i E₀ t}`. -/
def wave (q : Pole) (t : ℝ) : ℂ :=
  (q.residue : ℂ) * Complex.exp (-Complex.I * q.pos * (t : ℂ))

/-- Contribution of the poles in the upper half energy plane. Closing the energy contour
above gives `+i r e^{-i E₀ t}`, which is the response at times `t < 0`. -/
def precursor (w : World) (i : Fin w.n) (t : ℝ) : ℂ :=
  Complex.I *
    ((w.extraPoles i).map (fun q => if 0 < q.pos.im then wave q t else 0)).sum

/-- Contribution of the light pole and of all poles that are not in the upper half plane.
Closing the energy contour below gives `-i r e^{-i E₀ t}`, the response at `t ≥ 0`. -/
def aftermath (w : World) (i : Fin w.n) (t : ℝ) : ℂ :=
  -Complex.I *
    (Complex.exp (-Complex.I * (w.lightMass i : ℂ) * (t : ℂ)) +
      ((w.extraPoles i).map (fun q => if 0 < q.pos.im then 0 else wave q t)).sum)

/-- Response of species `i` at time `t` to a sharp kick at time `0`. -/
def response (w : World) (i : Fin w.n) (t : ℝ) : ℂ :=
  if 0 ≤ t then aftermath w i t else precursor w i t

/-- The response has no jump anywhere, in particular none at the kick, and every open
time interval before the kick contains a moment of nonzero response. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n,
    Continuous (response w i) ∧
    ∀ a b : ℝ, a < b → b ≤ 0 → ∃ t ∈ Set.Ioo a b, response w i t ≠ 0
```

## Check report (separate AI call)
MATCH: NO

FROM_WILD: NO

NOVELTY: KNOWN

NOTES:

**Verdict:** not worth keeping.

**MATCH**
- The two numbered claims do track `Result`: continuity, and a nonzero moment in every open interval before the kick. The surrounding English goes further.
- **"Not a burst confined to a short time before the cause":** `Result` only says the support has no gap. It says nothing about size. By the definition of `wave`, each upper-half-plane pole contributes magnitude |r|·e^{Γt/2} for t < 0. The signal therefore dies off going into the past over a time of order 1/Γ, with the narrowest such pole dominating. Physically it is a burst near the kick with an exponential tail.
- **"Time-domain form of the pole propagator":** `response` is a piecewise definition written by hand. No Fourier or contour theorem in the supplied Lean connects it to `energyPropagator` or `propagator`.
- **The ordinary particle jumping from 0 to -i:** this is not part of `Result`.

**FROM_WILD**
- **No jump:** this is the textbook link between large-energy falloff and smoothness at t = 0. The jump is -i times the sum of residues, and `UVFinite` says that sum is zero. The proof does not need the wrong sign for the partner, its heavier mass or its upper-half-plane position. Any pole set with total residue zero would do.
- **No silence:** acausality is already assumed, since the hypothesis puts a genuine singularity in the upper half-plane. `precursor` is then defined as the sum over exactly those poles. What remains is the linear independence of exponentials with distinct exponents. This restates the assumption in the time domain. Handling cancellation by other poles is careful bookkeeping, not new physics.
- **The continuity claim is also a modelling artifact:**
  - The model uses the same residue r in r/(p²+M²) and in r/(E-pos). Near its positive-energy pole, a relativistic propagator r/(E²-M²) has residue r/(2M), not r.
  - With the correct weights, zero total r does not make the positive-energy jump vanish. In the zero-width limit it is proportional to 1/(2m) - 1/(2M), which is nonzero for M > m.
  - With both energy poles kept, an ordinary particle's response is already continuous at t = 0. The retarded function is proportional to θ(t) sin(Et)/E. What jumps is its first time derivative, and the residue sum rule removes that jump.
  - So the advertised contrast with ordinary particles fails for the relativistic theory the hypothesis describes.

**NOVELTY**
- **Precursor, found in the literature:** Grinstein, O'Connell and Wise, "Causality as an emergent macroscopic phenomenon: The Lee-Wick O(N) model". Their Eq. 47, as extracted from the HTML version, gives the Lee-Wick resonance amplitude as θ(-w⁰)·e^{-iMw⁰}·e^{+Γw⁰/2}, against θ(w⁰)·e^{-iMw⁰}·e^{-Γw⁰/2} for a normal resonance (Eq. 35). That is the `precursor` term for one pole. It is stated there for large |w⁰|. https://arxiv.org/abs/0805.2156
- **Related, backward propagation:** Donoghue and Menezes describe reversed time propagation over timescales of order the inverse width. https://arxiv.org/abs/1908.04170
- **Related, original model:** decay products appearing before the parent particle. https://arxiv.org/abs/0704.1845
- **Related, precursors:** discussed in the Lee-Wick setting. https://arxiv.org/abs/0810.1928
- **Not found:** I did not find the exact two-part statement, or the t = 0 continuity claim, written out for Lee-Wick models. The paper in the first bullet does not appear to discuss t = 0. I rate it KNOWN because the precursor is published and the rest is standard Fourier and contour analysis, not because I found a verbatim match.
- **Searches run:**
  - Lee-Wick acausal response, precursors and residue sums
  - the Lee-Wick O(N) model and causality
  - higher-derivative propagators, superconvergence and continuity of the retarded function
  - Donoghue-Menezes Merlin modes and the arrow of causality
  - Coleman's "Acausality" and preacceleration
- **Limits:** I read the papers through automated extraction of the HTML versions, not directly. I could not get the text of Coleman's "Acausality".
