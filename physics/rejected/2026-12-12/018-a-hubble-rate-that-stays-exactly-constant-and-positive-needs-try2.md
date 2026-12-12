# A Hubble rate that stays exactly constant and positive needs a field frozen at an unstable critical point

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [018-a-hubble-rate-that-stays-exactly-constant-and-positive-needs-try2.lean](018-a-hubble-rate-that-stays-exactly-constant-and-positive-needs-try2.lean)

## Result
Take any World where the background Hubble rate is exactly constant and positive for all time, H(t) = H₀ > 0. That is eternal, exact de Sitter expansion. If the hypothesis holds, four things follow:
1. the scalar fields do not move: φ(t) = φ(0) for all t;
2. the frozen point p = φ(0) is a critical point of the potential: every ∂ᵢV(p) = 0;
3. the expansion rate fixes the vacuum energy there: V(p) = 3 Mpl² H₀²;
4. p is **not** a local minimum of V, so it is a hilltop or a saddle.

So exact de Sitter expansion cannot rest in a stable vacuum. Only fields balanced on an unstable critical point can hold it up. Dark energy that looks exactly constant would have to sit on a hilltop or a saddle.

## How it follows from the hypothesis
1. **Energy balance.** Let ρ(t) = ½Σφᵢ'² + V(φ(t)). V and φ are both C², so the chain rule applies. Combined with the Klein–Gordon equations it gives ρ' = Σφᵢ'φᵢ'' + Σφᵢ'∂ᵢV = −3H₀ Σφᵢ'². The proof expands fderiv V(φ), applied to the velocity, in the coordinate basis (`clm_apply_sum`).
2. **ρ is constant.** With H ≡ H₀, the Friedmann constraint gives ρ(t) = 3Mpl²H₀² for every t, so ρ' = 0.
3. **The fields freeze.** Derivatives are unique, so 3H₀ Σφᵢ'² = 0. H₀ > 0 and every term is non-negative, so each φᵢ'(t) = 0. The mean-value theorem (`is_const_of_deriv_eq_zero`) then gives φ(t) = φ(0).
4. **It is a critical point.** The velocity is identically zero, so φᵢ'' = 0 too. Klein–Gordon at t = 0 then leaves ∂ᵢV(φ(0)) = 0.
5. **Its energy is positive.** Friedmann at t = 0 with zero velocity gives V(φ(0)) = 3Mpl²H₀². This is > 0 because Mpl > 0 and H₀ > 0.
6. **It is not a minimum.** If φ(0) were a local minimum, it would be a metastable de Sitter vacuum. The hypothesis forbids that.

## Why the hypothesis is needed
Take n = 0, V ≡ 3, Mpl = 1 and H ≡ 1. This World satisfies Klein–Gordon and Friedmann, and its expansion is exactly de Sitter with H₀ = 1. But the frozen point is a local minimum of the constant potential, with V = 3 > 0, so the last clause of Result fails. Steps 1 to 5 hold in every World. Only the hypothesis rules out a stable resting point, and that is what turns "exact de Sitter" into "unstable de Sitter".

```lean
/-- Eternal exact de Sitter expansion (constant positive Hubble rate) forces the fields to be
frozen at a critical point of the potential, with vacuum energy `3 Mpl² H₀²`, and that point
is not a local minimum: the de Sitter phase sits on a hilltop or saddle. -/
def Result (w : World) : Prop :=
  ∀ H0 : ℝ, 0 < H0 → (∀ t, w.H t = H0) →
    (∀ t, w.φ t = w.φ 0) ∧
    (∀ i, fderiv ℝ w.V (w.φ 0) (Pi.single i 1) = 0) ∧
    w.V (w.φ 0) = 3 * w.Mpl ^ 2 * H0 ^ 2 ∧
    ¬ IsLocalMin w.V (w.φ 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO, borderline).** Clauses 1 to 4 of the English do match the four conjuncts of Result. The headline, the conclusion paragraph and the gloss on clause 4 go further than Result does:
  - "Not a local minimum" is not the same as "a hilltop or a saddle." A C² critical point that is not a minimum can also be degenerate, like x³ at 0 or a flat direction with higher-order descent. Result proves nothing about the Hessian.
  - "Unstable critical point" claims dynamical instability. Result proves only ¬IsLocalMin, and with Hubble friction those two are not the same thing.
  - "Only fields balanced on an unstable critical point can hold it up" and "dark energy that looks exactly constant would have to sit on a hilltop" stretch an *exactly* constant H for all t into a statement about observed dark energy. Result says nothing about approximately constant H.
  - These are framing overreaches, not wrong theorems. Under the "if unsure, NO" rule this counts as NO.
- **FROM_WILD (NO).** Clauses 1 to 3 (fields freeze, critical point, V = 3Mpl²H₀²) follow from the modelling assumptions alone (KG + Friedmann + H constant). This is the standard textbook energy-balance argument (ρ̇ = −3Hφ̇²), and the write-up admits that "Steps 1 to 5 hold in every World." Clause 4 just instantiates the Hypothesis at p = φ(0). Step 5 shows V(p) > 0, so the Hypothesis ¬∃p, IsLocalMin V p ∧ V p > 0 gives ¬IsLocalMin V(φ0) in one line. The wild content does nothing beyond a direct specialisation. The Result amounts to "textbook lemma ∧ Hypothesis applied to that lemma's output point." The counterexample (V ≡ 3) only shows the Hypothesis isn't redundant, not that it is used non-trivially.
- **NOVELTY (KNOWN).** Exact dS in a scalar + gravity FRW model requiring φ̇ = 0 at a critical point with V = 3Mpl²H² is standard cosmology. That under the dS conjecture any dS critical point must be non-minimal (tachyonic or maximum) is exactly the content of the refined dS swampland conjecture (Garg–Krishnan; Ooguri–Palti–Shiu–Vafa 2018). That conjecture forbids dS minima and explicitly allows unstable dS maxima. Sources found:
  - [Further refining the de Sitter swampland conjecture (Andriot–Roupec, arXiv:1811.08889)](https://arxiv.org/pdf/1811.08889): describes the refined conjecture as "would only forbid de Sitter minima but allow maxima, i.e. unstable (tachyonic) de Sitter solutions"
  - [ar5iv version](https://ar5iv.arxiv.org/html/1811.08889)
  - [arXiv:1811.00554](https://arxiv.org/pdf/1811.00554)
  - [From Swampland to Phenomenology and Back (arXiv:1904.05357)](https://arxiv.org/pdf/1904.05357)
  - [Dark energy from string theory: an introductory review (arXiv:2603.25797)](https://arxiv.org/pdf/2603.25797)
- **Verdict: not worth keeping.** It is a restatement of the hypothesis attached to a textbook lemma, and the English oversells it ("hilltop or saddle," "unstable").
