# Lee–Wick UV finiteness makes the real-energy response fall off faster than 1/E

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [072-lee-wick-uv-finiteness-makes-the-real-energy-response-fall-o-try3.lean](072-lee-wick-uv-finiteness-makes-the-real-energy-response-fall-o-try3.lean)

## Result
For every species i, let G_i(E) be the energy-plane propagator. Along the real energy axis, E · G_i(E) → 0 as E → +∞. So each response falls off faster than 1/E.

An ordinary particle cannot do this. Its light pole alone gives E · G(E) → 1.

The Euclidean finiteness condition is stated in terms of the masses M_q only. The energy-plane function places its poles at the complex positions pos_q, including the acausal upper-half-plane partner. These are two different functions. The only things they share are the residues, and that link is enough to carry the result across.

## How it follows from the hypothesis
1. (`real_term`, `real_sum`) For any residue r and shift a, p · r/(p + a) → r as p → ∞. Adding these limits over the list of extra poles shows that p · Σ_q r_q/(p + M_q²) tends to Σ_q r_q.
2. (`prop_limit`) So p · D_i(p) tends to 1 + Σ_q r_q. The 1 comes from the positive-norm light pole.
3. (`sum_rule`) The hypothesis says p · D_i(p) → 0 (UV finiteness, which the wrong-sign partner provides). Limits are unique, so 1 + Σ_q r_q = 0: each species' poles carry zero net norm.
4. (`inv_shift_tendsto`, `cx_term`) In the energy plane, ‖E − c‖ ≥ E − ‖c‖, so (E − c)⁻¹ → 0. Also E · r/(E − c) = r + r c (E − c)⁻¹. So each term E · r/(E − pos) tends to r, whichever half-plane pos lies in.
5. (`cx_sum`, `energy_limit`) Adding these up, E · G_i(E) tends to 1 + Σ_q r_q.
6. (`main`) Substituting the sum rule from step 3 gives E · G_i(E) → 0.

## Why the hypothesis is needed
`plainWorld` has one species and no partner. There E · G(E) = E/(E − 1) → 1. By `energy_limit` and uniqueness of limits, the claimed limit 0 would force 1 = 0. The cancellation needs a negative total residue, and that requires a wrong-sign (ghost) pole whose weight exactly cancels the light particle's. That is the Lee–Wick partner.

```lean
/-- The real-energy response of every species decays faster than `1/E`:
`E · G_i(E) → 0` as `E → +∞` along the real axis. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n,
    Filter.Tendsto (fun x : ℝ => (x : ℂ) * energyPropagator w i (x : ℂ))
      Filter.atTop (nhds 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline says that for every species, E·G_i(E) → 0 as E → +∞ along the real axis. That is exactly what `Result` states. The English also adds commentary that `Result` doesn't contain: "an ordinary particle cannot do this", and the requirement for a wrong-sign pole whose weight "exactly cancels". This commentary is roughly backed by `notAlways` plus the sum rule. One caveat: the cancelling weight can be spread over several negative-residue poles, so it need not come from a single partner. The core claim matches.
- **FROM_WILD: NO.** The proof uses only the `UVFinite` conjunct of `Hypothesis`. From p·D(p) → 0, partial fractions give the residue sum rule 1 + Σ r_q = 0. Any rational function Σ r_k/(E − c_k) satisfies E·f(E) → Σ r_k, whatever the positions c_k are. So the result is "leading 1/x coefficient equals 0 in one representation, so it equals 0 in another representation with the same residues". That is elementary asymptotics of partial fractions.
- **The wild parts play no role.** The proof's own step 4 says the limit holds "whichever half-plane pos lies in". The upper-half-plane position (0 < Im pos), the `PoleAt` singularity, the microscopic acausality and the effects-before-causes claim are never used. `PairUVFinite` is also unused, and so are the mass ordering and positive width. The "wrong sign" is just whatever negative residue the sum rule forces. You could delete every acausality clause from `Hypothesis` and `Result` would still follow. It would also follow in any Pauli–Villars-regulated theory with causal (lower-half-plane) ghosts. The physics content therefore collapses to "UV-softened propagator ⇒ residues sum to zero", which is the textbook Pauli–Villars / superconvergence condition.
- **The toy model is also weak.** `energyPropagator` uses near-pole linear forms 1/(E − m), not relativistic 1/(E² − m²). It is a different function from the Euclidean propagator: the two share only their residues, as the write-up admits. So the "real-energy response" in the result is a construct of the model, not a physical observable of the Lee–Wick theory.
- **NOVELTY.** That a softer UV falloff forces a sum rule on the residues is standard in Pauli–Villars regularisation and in the Lee–Wick literature. One search turned up related sum rules but no source stating "residues sum to zero" in exactly these words:
  - [arXiv:1812.03603](https://arxiv.org/pdf/1812.03603) (also at [par.nsf.gov](https://par.nsf.gov/servlets/purl/10098230)) says the Lee–Wick propagator's 1/q⁴ falloff forces a normalisation sum rule on the conjugate-pole residues. It also compares Lee–Wick fields to Pauli–Villars regulators made dynamical.
  - [arXiv:2605.29047](https://arxiv.org/pdf/2605.29047) derives a residue sum rule for ghost poles.
  - [arXiv:1403.3132](https://arxiv.org/pdf/1403.3132) and [arXiv:2202.10483](https://arxiv.org/pdf/2202.10483) describe the wrong-sign Pauli–Villars-type fields as what improves UV behaviour.

  This counts as known mathematics plus a known physical fact.
- **Verdict.** Not worth keeping. The result is a restatement of the finiteness assumption, passed through a model-specific change of variables, and it does not touch the acausal "effects precede causes" claim.

Search used: "Lee-Wick propagator residues sum to zero spectral sum rule Pauli-Villars superconvergence".

Sources:
- [arXiv:1812.03603](https://arxiv.org/pdf/1812.03603)
- [par.nsf.gov/servlets/purl/10098230](https://par.nsf.gov/servlets/purl/10098230)
- [arXiv:2605.29047](https://arxiv.org/pdf/2605.29047)
- [arXiv:1403.3132](https://arxiv.org/pdf/1403.3132)
- [arXiv:2202.10483](https://arxiv.org/pdf/2202.10483)
