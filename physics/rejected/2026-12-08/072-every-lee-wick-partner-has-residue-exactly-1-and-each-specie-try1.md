# Every Lee-Wick partner has residue exactly -1, and each species' pole residues sum to zero

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [072-every-lee-wick-partner-has-residue-exactly-1-and-each-specie-try1.lean](072-every-lee-wick-partner-has-residue-exactly-1-and-each-specie-try1.lean)

## Result

For every species `i`:

1. There is an extra pole `q` with residue exactly `-1`. It is heavier than the light pole and lies in the upper half of the energy plane. So it is an acausal ghost whose norm exactly cancels the norm of the light state.
2. The residues of all extra poles of species `i` add up to exactly `-1`. With the light pole's `+1` included, the residues of every propagator sum to zero.

The partner already carries `-1`, so the residues of any other extra poles must cancel each other out. The hypothesis only says the partner's residue is negative. Two things here are new: the exact value `-1`, and the balance across all poles of the full propagator.

## How it follows from the hypothesis

1. `tend_frac`: for any constants `c` and `r`, `p · r/(p + c) → r` as `p → ∞`. For large `p` we write `p·r/(p+c) = r - r·c/(p+c)`, and the last term goes to 0.
2. `tend_sum`: induction on the list of extra poles gives `p · Σ_q r_q/(p + M_q²) → Σ_q r_q`.
3. `pair_limit`: applying step 1 to the light pole and to the partner gives `p · D_pair(p) → 1 + r_q`.
4. `full_limit`: steps 1 and 2 together give `p · D(p) → 1 + Σ_q r_q` for the full propagator.
5. `main`: the hypothesis gives `PairUVFinite` and `UVFinite`, both with limit 0. Limits are unique, so `1 + r_q = 0` and `1 + Σ r_q = 0`. That means `r_q = -1` and `Σ r_q = -1`. The hypothesis also directly gives that the partner is heavier and has `Im pos > 0`.

## Why the hypothesis is needed

The ordinary world `plainWorld` has no extra poles. It has no partner pole, and its residue sum is `0` rather than `-1`, so `Result` fails there (`needs`). The residues are forced to be exactly `-1` and to sum to zero only by the wild claim's UV cancellation, the improved power counting that comes from a wrong-sign partner. Without that claim the residues are unconstrained.

```lean
/-- Every species has a heavier, acausal partner of residue exactly `-1`,
and the residues of all extra poles sum to exactly `-1` (total residue zero). -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n,
    (∃ q ∈ w.extraPoles i, q.residue = -1 ∧ w.lightMass i < q.mass ∧ 0 < q.pos.im) ∧
    ((w.extraPoles i).map Pole.residue).sum = -1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English says what `Result` says: a partner pole with residue exactly −1, heavier than the light pole, with Im pos > 0, and extra-pole residues summing to −1, so all residues sum to 0. "Acausal ghost whose norm exactly cancels" is commentary, but it matches the content. One point: the −1 partner in `Result` is existentially quantified, so it is not tied to "the" Lee–Wick partner. That is harmless here.

**FROM_WILD: NO.** The result is a fact about partial fractions, not about Lee–Wick physics.
- p·Σ rᵢ/(p+mᵢ²) → Σ rᵢ is elementary asymptotics. Requiring 1/p² cancellation forces Σ residues = 0. That is the textbook Pauli–Villars sum rule (Σ cᵢ = 0), from 1949.
- `PairUVFinite` is a stipulation inserted by the modeller ("the partner alone does the cancelling"). Reading r_q = −1 off it is a one-line limit computation, not a consequence of the physics.
- The wild parts are the upper-half-plane pole, `PoleAt` and acausality. They play no role in the derivation. `0 < q.pos.im` and `lightMass < q.mass` are copied directly from the hypothesis.
- The "Why the hypothesis is needed" argument (plainWorld fails) shows only that something is assumed. It does not show the wild part does any work. Any ordinary Pauli–Villars-regulated, causal propagator, with the regulator pole placed at M − iΓ/2, satisfies the same residue conclusions.
- So this restates the UV-finiteness assumption plus a pass-through of hypothesis conjuncts. It has nothing to do with "effects precede causes."

**NOVELTY: KNOWN.** The minimal Lee–Wick propagator 1/(p²−m²) − 1/(p²−M²), with equal and opposite residues giving 1/p⁴ UV falloff, is the standard starting point of Grinstein–O'Connell–Wise and of Lee–Wick (1969–70). The Lee–Wick literature explicitly frames it as a dynamical Pauli–Villars regulator. No source states it under the name "sum of residues zero," but it is the standard PV cancellation condition. One search was run; sources:
- [Grinstein–O'Connell–Wise, arXiv:0704.1845](https://web3.arxiv.org/pdf/0704.1845)
- [The Lee Wick Standard Model, arXiv:0908.3872](https://arxiv.org/pdf/0908.3872)
- [Fakeons and Lee-Wick Models, arXiv:1801.00915](https://arxiv.org/pdf/1801.00915)
- [arXiv:1812.03603](https://arxiv.org/abs/1812.03603v2)
- [Lee-Wick pseudo-electrodynamics, arXiv:2411.00314](https://arxiv.org/pdf/2411.00314)

**Verdict:** not worth keeping. It is a trivial Pauli–Villars residue sum rule, and the acausality claim plays no part in it.
