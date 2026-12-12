# Lee–Wick residue sum rule: the acausal partner has residue exactly -1 and all residues sum to zero

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [072-lee-wick-residue-sum-rule-the-acausal-partner-has-residue-ex-try1.lean](072-lee-wick-residue-sum-rule-the-acausal-partner-has-residue-ex-try1.lean)

## Result
For every species, the residues of all poles of the full propagator add up to zero: `1 + Σ_q r_q = 0`. The light pole contributes `+1`, so the extra poles together contribute exactly `-1`. In addition, the acausal pole in the upper half energy plane has residue exactly `-1`. It is therefore a ghost whose norm is exactly opposite to the ordinary particle's, not just some negative number. The hypothesis itself only says that the partner's residue is negative, and it says nothing about the total residue of the full spectrum.

## How it follows from the hypothesis
1. Lemma `t1`: for any real numbers `r` and `c`, `p · r/(p + c) → r` as `p → ∞`. The proof writes `p·r/(p+c) = r·(1 - c/(p+c))` and uses `c/(p+c) → 0`.
2. Lemma `tlist`: by induction on the list of poles, `p · Σ_q r_q/(p + M_q²) → Σ_q r_q`.
3. Apply step 1 with `r = 1` and add step 2. This gives `p · D(p) → 1 + Σ_q r_q` for the full Euclidean propagator. The hypothesis says `p · D(p) → 0` (UV finiteness). Limits in ℝ are unique, so `1 + Σ_q r_q = 0`.
4. Apply step 1 to the light pole and to the partner `q` alone. This gives `p · D_pair(p) → 1 + r_q`. The hypothesis says this limit is `0` (the partner by itself does the cancelling). Uniqueness of limits gives `r_q = -1`.
5. The same `q` lies in the upper half-plane (`0 < Im pos`), because the hypothesis places it there. So the acausal pole has residue exactly `-1`.

## Why the hypothesis is needed
In the ordinary world `plainWorld` there are no extra poles. The residue sum is then `1 + 0 = 1 ≠ 0`, and there is no acausal pole at all, so the Result fails. The sum rule and the exact `-1` come only from the Lee–Wick cancellation conditions. They do not come from the modelling assumptions in `World`.

```lean
/-- Residue sum rule and exact unit ghost residue for every species. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n,
    1 + ((w.extraPoles i).map Pole.residue).sum = 0 ∧
    ∃ q ∈ w.extraPoles i, 0 < q.pos.im ∧ q.residue = -1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The core English statement matches Result: for every species, 1 + Σ r_q = 0, and some extra pole with Im pos > 0 has residue exactly −1. Two caveats.
  - The English says the hypothesis "says nothing about the total residue of the full spectrum." That is false. `UVFinite` says exactly that, as point 1 under FROM_WILD shows. This sentence is about the hypothesis, not about Result, so I still answered YES.
  - The word "residue" means two different things here. `residue` is the coefficient in the Euclidean form r/(p²+M²). In `energyPropagator` the same number is reused as the coefficient of 1/(E − pos). Physically, the energy-plane residue of 1/(p²+M²) is about 1/(2M), not 1. So "the acausal pole has residue −1" only holds in the model's own convention.
- **FROM_WILD: NO. Result restates two conjuncts of the hypothesis, and the wild parts play no role.**
  1. `UVFinite` says p·D(p) → 0. A finite sum of r/(p+M²) terms always has p·D → 1 + Σr. So `UVFinite` is simply the sum rule 1 + Σr = 0 written as a limit. Getting it back takes nothing beyond uniqueness of limits.
  2. `PairUVFinite` says p·(1/(p+m²) + r_q/(p+M²)) → 0, which is just r_q = −1 in disguise. The hypothesis's "residue < 0" is therefore redundant. The claim that Result upgrades "negative" to "exactly −1" is false: −1 was already assumed.
  3. `0 < q.pos.im` is copied straight from the hypothesis into Result. The wild ingredients are acausality, the upper-half-plane `PoleAt`, mass ordering, and nonzero width. None of them is used to derive anything.
  4. The `plainWorld` counterexample only shows that the hypothesis is not vacuous. It does not show that the conclusion needs the wild physics.
- **NOVELTY: KNOWN.** That a 1/p⁴ propagator splits into a normal pole plus a ghost of residue exactly −1, with the residues summing to zero (Pauli–Villars-style superconvergence), is textbook. It is how Grinstein–O'Connell–Wise set up the Lee–Wick Standard Model in the first place: the Lee–Wick propagator is written as 1/(p²−m²) − 1/(p²−M²). This is a standard step, not a new result.
- **Verdict:** not worth keeping. It is the hypothesis's own finiteness conditions rewritten as an algebraic identity.
- **Search:** "Lee-Wick propagator residue -1 partner cancels 1/p^4 Pauli-Villars sum of residues zero". Sources:
  - [The Lee Wick Standard Model (arXiv:0908.3872)](https://arxiv.org/pdf/0908.3872)
  - [Fakeons and Lee-Wick models (arXiv:1801.00915)](https://arxiv.org/pdf/1801.00915)
  - [Higher-derivative Wess-Zumino model (arXiv:1212.6613)](https://arxiv.org/pdf/1212.6613)
  - [Asymptotic nonlocality (arXiv:2104.11195)](https://arxiv.org/pdf/2104.11195)
  - The original paper: [arXiv:0704.1845](https://arxiv.org/abs/0704.1845)
