# Lee-Wick finiteness fixes the acausal partner's residue at exactly -1 and makes the complex energy propagator fall faster than 1/|E|

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [072-lee-wick-finiteness-fixes-the-acausal-partner-s-residue-at-e-try3.lean](072-lee-wick-finiteness-fixes-the-acausal-partner-s-residue-at-e-try3.lean)

## Result
Assume every species has a Lee-Wick partner as in the hypothesis. Then for every species i the acausal partner pole q (the one with Im pos > 0 and mass above the light mass) has these properties:

1. **Exact residue.** Its residue is exactly -1, so it carries exactly the opposite norm of the light particle.
2. **Norm sum rule.** The residues of all extra poles of that species sum to exactly -1. Any further poles therefore have residues that cancel among themselves.
3. **Decay in the complex plane.** The energy-plane propagator, including its acausal pole, falls off faster than 1/|E| in every complex direction: for every ε > 0 there is an R with ‖E·G_i(E)‖ < ε whenever ‖E‖ > R.

The hypothesis only says that the partner's residue is negative, and it only states finiteness along the real Euclidean axis p² → +∞. The exact value -1 and the decay in all complex directions both have to be derived.

## How it follows from the hypothesis
1. `tend_term`: for any real r and c, p·r/(p+c) → r as p → ∞. This is the leading UV behaviour of each simple pole.
2. `pair_resid`: the pair propagator satisfies p·D_pair → 1 + r_q. The hypothesis clause `PairUVFinite` says the limit is 0. Limits are unique, so r_q = -1.
3. `tend_list`, `resid_sum`: by induction over the list of extra poles, p·D_i(p) → 1 + Σ r_q. `UVFinite` says this limit is 0, so Σ r_q = -1.
4. `cast_sum`: the same sum rule carried into ℂ.
5. `term_bound`: for 2‖a‖ ≤ ‖E‖, the bound ‖E·r/(E-a) - r‖ ≤ 2|r|‖a‖/‖E‖ holds, using ‖E-a‖ ≥ ‖E‖/2.
6. `list_bound`: by induction over the list, ‖E·Σ r_q/(E-pos_q) - Σ r_q‖ ≤ 2·Σ|r_q|‖pos_q‖/‖E‖.
7. `energy_decay`: the sum rule gives E·G_i(E) = (E/(E-m) - 1) + (E·S - Σ r_q). Each bracket is O(1/‖E‖) by steps 5 and 6. So ‖E·G_i(E)‖ ≤ K/‖E‖, which is below ε once ‖E‖ is large.
8. `main`: take the partner from the hypothesis. The clauses Im pos > 0 and m < M are kept so that the result names the acausal pole. Steps 2, 3 and 7 supply the rest.

## Why the hypothesis is needed
In an ordinary world with no partner (`plainWorld`, the light pole alone), no such pole exists. Also E·G(E) = E/(E-1) → 1, not 0. Without the wrong-sign partner and the UV cancellation, nothing ties the residues together and nothing pushes the energy-plane decay past 1/|E|.

```lean
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ∃ q ∈ w.extraPoles i, 0 < q.pos.im ∧ w.lightMass i < q.mass ∧
    q.residue = -1 ∧ ((w.extraPoles i).map (fun q => q.residue)).sum = -1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ E : ℂ, R < ‖E‖ → ‖E * energyPropagator w i E‖ < ε
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**1. MATCH: NO.** `Result` is existential. It says that for each species there is *some* extra pole q with Im pos > 0, mass above the light mass and residue −1. The English says more: it calls q "the acausal partner pole … (the one with Im pos > 0 and mass above the light mass)". That reads as if every such pole has residue −1, or as if there is only one. `Result` proves neither. A world can contain other extra poles in the upper half-plane, heavier than the light mass, with any residue at all. The sum rule only says the other residues add to zero; it does not pin any single one. The headline is also loose. It says "finiteness fixes the acausal partner's residue", but nothing about acausality enters the fixing. Im pos > 0 is just copied from the hypothesis and never used. Clauses 2 and 3 of the English do match.

**2. FROM_WILD: NO.** Every new piece of content comes from the trivial finiteness clauses, not from the wild physics.
- **Residue = −1.** The pair propagator gives p·D_pair → 1 + r. `PairUVFinite` says this limit is 0, so r = −1. The hypothesis clause already contains the answer; this is a restatement plus "limits are unique".
- **Σ r = −1.** The same one-line argument applied to `UVFinite`.
- **Decay faster than 1/|E| in the complex plane.** This is plain partial-fraction algebra: a finite sum of simple poles whose residues add to zero falls off like 1/|E|². It ignores which half-plane the poles sit in.
- **The acausal part is decorative.** The upper-half-plane position, the `PoleAt` singularity and the width > 0 are all carried through unused. The same theorem holds with every pole in the lower half-plane, i.e. a perfectly causal Pauli–Villars-style world. So none of the claimed significance comes from the "effects before causes" part.

**3. NOVELTY: KNOWN.** This is textbook material. Pauli–Villars regulators must satisfy residue sum rules, and the Lee–Wick propagator 1/(p²−m²) − 1/(p²−M²) has residues +1 and −1 and falls off like 1/p⁴. Lee–Wick theory is commonly described as promoting Pauli–Villars regulators to dynamical fields. Sources from one search, covering the 1/p⁴ falloff, the Pauli–Villars analogy and the wrong-sign residue:
- [Grinstein–O'Connell–Wise, arXiv:0704.1845](https://arxiv.org/abs/0704.1845) (the source cited in the hypothesis)
- [arXiv:2202.10483](https://arxiv.org/pdf/2202.10483) (Pauli–Villars / Lee–Wick connection)
- [arXiv:1812.03603](https://arxiv.org/abs/1812.03603v2) (massive poles and residues in Lee–Wick QFT)
- [arXiv:1801.00915](https://arxiv.org/pdf/1801.00915) (fakeons and Lee–Wick models)
- [arXiv:2411.00314](https://arxiv.org/pdf/2411.00314) (1/(p²)² falloff "à la Pauli–Villars")
- [arXiv:1210.8061](https://arxiv.org/pdf/1210.8061)

**Verdict: not worth keeping.** The "derived" residue −1 and the sum rule just restate the finiteness clauses. The complex-plane decay is generic algebra, and the acausality is never used.
