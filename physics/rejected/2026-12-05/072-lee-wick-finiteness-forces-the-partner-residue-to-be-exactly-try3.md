# Lee-Wick finiteness forces the partner residue to be exactly −1, the residues to sum to zero, and a positive (M²−m²)/p⁴ tail

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [072-lee-wick-finiteness-forces-the-partner-residue-to-be-exactly-try3.lean](072-lee-wick-finiteness-forces-the-partner-residue-to-be-exactly-try3.lean)

## Result

Take any world that satisfies the Lee-Wick hypothesis, and any species `i` with light mass `m`. Then:

1. **Total norm is zero.** The residues of all extra poles add up to exactly −1. Together with the light pole's residue of +1, the full propagator has zero total residue: `1 + Σ_q r_q = 0`.
2. **The partner's residue is exactly −1.** Some partner pole `q` has mass `M > m` and residue exactly `−1`. This is a precise value, not just "negative". It follows that the residues of all remaining extra poles add up to zero.
3. **The tail is set by the mass gap.** The light-plus-partner propagator falls off at large Euclidean momentum as `(M² − m²)/p⁴`. More precisely, `p⁴ · D_pair(p²) → M² − m²`. This coefficient is strictly positive. So even though the partner has negative norm, the paired propagator approaches its tail from the positive side, and the strength of that tail is fixed entirely by the two masses.

## How it follows from the hypothesis

1. `tend_frac`: for any constants `b` and `r`, `p · r/(p + b) → r` as `p → ∞`. The proof writes this as `r(1 − b/(p + b))` once `p > −b`.
2. `mul_list` and `list_tend`: by induction on the list of extra poles, `p · Σ_q r_q/(p + M_q²)` equals `Σ_q p · r_q/(p + M_q²)`. That sum tends to `Σ_q r_q`.
3. `uv_limit`: combining steps 1 and 2, `p · D(p) → 1 + Σ_q r_q` for every world, whether or not the hypothesis holds.
4. The hypothesis says `UVFinite`, which means the same function tends to `0`. Limits are unique, so `1 + Σ_q r_q = 0`.
5. `pair_limit`: in the same way, `p · D_pair(p) → 1 + r_q`. The hypothesis says `PairUVFinite`, so by uniqueness of limits `r_q = −1`.
6. `pair_tail`: with `r_q = −1` and `p > 0`, the identity `p² · D_pair = (M² − m²) · (p/(p + m²)) · (p/(p + M²))` holds. Each factor tends to 1 by step 1, so `p⁴ · D_pair → M² − m²`.
7. The hypothesis gives `m < M`, and `m > 0`. Therefore `M² − m² = (M − m)(M + m) > 0`.

## Why the hypothesis is needed

The plain world has one species and no extra poles. There, the residues add up to `1 + 0 = 1 ≠ 0`, and no partner exists, so `Result` fails. In general, the exact value −1, the zero sum rule and the positive tail coefficient come only from the finiteness claims of the hypothesis, combined with the heavy-mass ordering it also asserts. Step 3 shows that without the hypothesis, the natural limit is `1 + Σ_q r_q`, which can be any real number.

```lean
/-- Sum of the residues of all extra poles of species `i`. -/
def residueSum (w : World) (i : Fin w.n) : ℝ :=
  ((w.extraPoles i).map Pole.residue).sum

/-- Zero total spectral weight, a partner of residue exactly `-1`, and a positive
`(M² - m²)/p⁴` tail of the light-plus-partner propagator. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, 1 + residueSum w i = 0 ∧
    ∃ q ∈ w.extraPoles i, w.lightMass i < q.mass ∧ q.residue = -1 ∧
      0 < q.mass ^ 2 - w.lightMass i ^ 2 ∧
      Filter.Tendsto (fun p2 : ℝ => p2 ^ 2 * pairProp (w.lightMass i) q p2) Filter.atTop
        (nhds (q.mass ^ 2 - w.lightMass i ^ 2))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (yes, barely).** The English mostly follows Result. Result says `1 + residueSum = 0`, there is a partner with `m < M`, its residue is `= -1`, `M² − m² > 0`, and `p2²·pairProp → M² − m²`, where `p2 = p²`, so this is the p⁴ tail. Two statements in the English do not appear in Result. One is "the remaining extra poles' residues sum to zero". The other is "approaches its tail from the positive side". Both follow in one line from the stated parts, so this is a little more than Result says, but not a wrong claim. The title "finiteness forces" is accurate.
- **FROM_WILD (no).** The wild part of the hypothesis is the acausality: the partner pole sits in the upper half-plane, `0 < q.pos.im`, and `PoleAt` holds there. Result uses neither. The negative-residue and width conditions are also not used. Result only unpacks the two finiteness clauses, `UVFinite` and `PairUVFinite`, plus the mass ordering `m < M`.
  - For any list of poles, `p·Σ r_q/(p+M_q²) → Σ r_q` is basic real analysis. So "p·D → 0" is the same statement as "residues sum to zero". The same goes for "p·D_pair → 0" and "the partner's residue is −1".
  - With the residue at −1, the identity `1/(p²+m²) − 1/(p²+M²) = (M²−m²)/((p²+m²)(p²+M²))` gives the 1/p⁴ tail. Its sign comes straight from `m < M`, which the hypothesis assumes.
  - All of this restates the finiteness condition that went into the definition (the Pauli–Villars cancellation), plus high-school algebra. Nothing in it is about causality or about Lee–Wick physics in particular.
- **NOVELTY (known).** Lee–Wick took the Pauli–Villars regulator, whose residue is −1, and made it a physical field. That is how Grinstein, O'Connell and Wise frame their paper, and the falloff it gives is a standard part of that framing. Wise's review says the Lee–Wick propagator goes as 1/q⁴ at large momentum. The identity behind the (M²−m²)/p⁴ coefficient is basic algebra on the propagator. I did not find that exact line written out in the search results, but it is not new.
- **Verdict: not worth keeping.** This is the textbook Pauli–Villars sum rule read back out of how finiteness was encoded. The acausal content plays no part.

Sources:
- [Grinstein, O'Connell, Wise, arXiv:0704.1845](https://www.arxiv.org/abs/0704.1845)
- [The Lee Wick Standard Model (review), arXiv:0908.3872](https://arxiv.org/pdf/0908.3872)
- [One-Loop Renormalization of Lee-Wick Gauge Theory](https://ar5iv.arxiv.org/html/0801.4034)
- [The Lee-Wick Fields out of Gravity, arXiv:0705.3287](https://arxiv.org/pdf/0705.3287)
