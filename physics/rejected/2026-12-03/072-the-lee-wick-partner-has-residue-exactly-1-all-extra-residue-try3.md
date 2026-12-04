# The Lee–Wick partner has residue exactly -1, all extra residues sum to -1, and the softened propagator falls off as (M² - m²)/p⁴

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [072-the-lee-wick-partner-has-residue-exactly-1-all-extra-residue-try3.lean](072-the-lee-wick-partner-has-residue-exactly-1-all-extra-residue-try3.lean)

## Result
In every species of a Lee–Wick world, the residues of all extra poles add up to exactly -1. The light pole's norm is cancelled exactly, so any further extra poles carry zero net residue. There is also a partner pole with these properties:
- its residue is exactly -1, an exact equal-and-opposite norm;
- it is heavier than the light state;
- the light-plus-partner propagator falls off like a 1/p⁴ propagator, `p⁴ · D_pair(p²) → M² - m²`, where p⁴ is written `p2^2` in the Lean statement.

The coefficient M² - m² is positive. So the improved UV falloff is exactly one power faster, and its size is set by the mass splitting between the ghost and the light particle.

## How it follows from the hypothesis
1. Lemma `tendsto_term`: for any `r`, `c`, `p · r/(p + c) → r` as `p → ∞`. This holds because `p·r/(p+c) = r - rc/(p+c)` once `p + c ≠ 0`.
2. Lemma `tendsto_sum`: by induction on the list of extra poles, `p · Σ_q r_q/(p + M_q²) → Σ_q r_q`.
3. Lemma `pair_residue`: `p · D_pair(p) → 1 + r` by step 1. The hypothesis says the partner alone makes this limit 0. Limits are unique, so `r = -1`. The hypothesis only gives `r < 0`; the exact value is new.
4. Lemma `full_sum`: `p · D(p) → 1 + Σ r_q` by steps 1 and 2. The hypothesis says the full propagator is UV-finite. Limits are unique, so `Σ r_q = -1`.
5. Lemma `pair_tail`: once `r = -1`, for `p > 0` we have `p² · D_pair = (M² - m²) · (p/(p+m²)) · (p/(p+M²))`. Each factor tends to 1 by step 1, so the limit is `M² - m²`.
6. `main`: take the partner `q` given by the hypothesis. Combine steps 3, 4 and 5 with the mass ordering `m < M` from the hypothesis.

## Why the hypothesis is needed
In an ordinary world with no extra poles (`plainWorld`), the sum of extra residues is the empty sum 0, not -1. So `Result` fails there. The exact sum rule comes from the hypothesis's demand that ghost poles make the propagator UV-finite. The value -1 of the partner's residue and the coefficient of the 1/p⁴ tail both come from its demand that the partner alone does the cancelling. Positivity of the coefficient comes from the partner being heavier.

```lean
/-- Lee–Wick sum rule and softened UV tail. In every species the extra-pole residues sum to
exactly `-1`, and there is a heavier partner of residue exactly `-1` whose pair propagator
falls off as `(M² - m²)/p⁴`. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n,
    ((w.extraPoles i).map Pole.residue).sum = -1 ∧
    ∃ q ∈ w.extraPoles i, q.residue = -1 ∧ w.lightMass i < q.mass ∧
      Filter.Tendsto (fun p2 => p2 ^ 2 * pairProp (w.lightMass i) q p2) Filter.atTop
        (nhds (q.mass ^ 2 - w.lightMass i ^ 2))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches `Result`. Every claim in it is either stated in `Result` or follows directly from it: residues sum to −1; there is a partner with residue exactly −1; that partner is heavier, so M² − m² > 0; and p⁴·D_pair → M² − m². "The other extra poles carry zero net residue" is just the sum rule minus the partner's −1. The English does not add anything `Result` doesn't support.
- **FROM_WILD:** NO. The result uses only the two UV-finiteness conjuncts (`PairUVFinite`, `UVFinite`) and the mass ordering. Nothing wild in the hypothesis is used: not the upper-half-plane pole position (`0 < q.pos.im`), not `PoleAt` (the acausality claim), and not the width. With the propagator modelled as a sum of simple poles in p², the steps are elementary:
  - p·Σ r_q/(p+M_q²) → Σ r_q, so p·D(p) → 1 + Σ r_q.
  - Finiteness is therefore *equivalent* to Σ r_q = −1. That is the standard Pauli–Villars/superconvergence condition.
  - The same reasoning gives r = −1 for the pair.
  - The 1/p⁴ tail is the partial-fraction identity 1/(p²+m²) − 1/(p²+M²) = (M²−m²)/((p²+m²)(p²+M²)).

  So the "result" mostly restates the hypothesis's finiteness assumption, recast as a residue sum rule, plus some high-school algebra. It is about Pauli–Villars regularisation, not microscopic acausality. The causality part of the hypothesis is decorative here. (The hypothesis's own `r < 0` already gives the wrong sign.)
- **NOVELTY:** KNOWN. The fact that a Lee–Wick/Pauli–Villars partner has residue −1 and makes the propagator fall off as 1/p⁴ is textbook material, and it is in the GOW paper itself. The search found statements that the "Lee-Wick propagator asymptotically goes as 1/q⁴", that the massive field is a negative-norm ghost with propagator −i/(p²−M²), and the identity 1/q² − 1/(q²−M²) written out explicitly as the Pauli–Villars analogy. None of the sources prints the exact coefficient M² − m², but it is a one-line partial-fraction step.
- **Verdict:** Not worth keeping. It is a trivial algebraic consequence of the finiteness assumption, it does not use the wild (acausal) content, and it is already known.

Sources:
- [Grinstein, O'Connell, Wise – The Lee-Wick Standard Model (arXiv:0704.1845)](https://ar5iv.labs.arxiv.org/html/0704.1845)
- [A Higher-Derivative Lee-Wick Standard Model (0811.4150)](https://ar5iv.labs.arxiv.org/html/0811.4150)
- [The Lee-Wick Fields out of Gravity (0705.3287)](https://arxiv.org/pdf/0705.3287)
- [No Lee-Wick Fields out of Gravity (0903.3851)](https://arxiv.org/pdf/0903.3851)
- [Massive poles in Lee-Wick quantum field theory (1812.03603)](https://arxiv.org/pdf/1812.03603)
- [Phenomenology of Lee-Wick theory (1210.8061)](https://arxiv.org/pdf/1210.8061)
