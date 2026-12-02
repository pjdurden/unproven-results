# In a finite Lee-Wick theory each partner has residue exactly -1, every species' residues sum to zero, and the light-plus-partner Euclidean propagator stays positive

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [072-in-a-finite-lee-wick-theory-each-partner-has-residue-exactly-try3.lean](072-in-a-finite-lee-wick-theory-each-partner-has-residue-exactly-try3.lean)

## Result
For every species `i` in a world that satisfies the Lee-Wick hypothesis:

1. **Total-norm sum rule.** The residues of all poles of the species add up to zero: `1 + Σ_q r_q = 0`. The light pole contributes `+1`, so the extra poles must carry exactly one unit of negative norm between them.
2. **Partner residue.** There is a heavier partner pole whose residue is exactly `-1`. Its negative norm cancels the light pole's norm exactly, not just approximately.
3. **Positivity.** This partner has negative norm, yet the Euclidean propagator of the light pole plus the partner, `1/(p²+m²) - 1/(p²+M²)`, is strictly positive for every `p² ≥ 0`.

## How it follows from the hypothesis
1. `tend_frac`: for any constant `a`, `p/(p+a) → 1` as `p → ∞`. Write it as `1 - a/(p+a)` and note that `a/(p+a) → 0`.
2. `tend_list`: by induction on the list of extra poles, `p · Σ_q r_q/(p+M_q²) → Σ_q r_q`. Each term rewrites as `r_q · p/(p+M_q²)`.
3. `limit_full`: so `p · D_i(p) → 1 + Σ_q r_q` for the full propagator. The hypothesis says this limit is `0` (`UVFinite`). Limits in ℝ are unique, which gives the sum rule.
4. `limit_pair`: in the same way, `p · D_pair(p) → 1 + r_q`. The hypothesis says this limit is also `0` (`PairUVFinite`), so `r_q = -1`.
5. Positivity: with `r_q = -1` and `0 < m < M` (the partner is heavier), we get `p²+m² < p²+M²`. So `1/(p²+M²) < 1/(p²+m²)`, and the pair propagator is positive.

## Why the hypothesis is needed
The finiteness clauses are what fix the residues. Without them, a residue can be anything. Take an ordinary theory with no partner (`plainWorld`): the total norm there is `1`, not `0`, so the sum rule fails. That world is the witness in `needs`. The positivity part uses the hypothesised mass ordering `m < M` together with the residue value that finiteness forces.

```lean
/-- Total norm (sum of residues, light pole included) of species `i`. -/
def totalNorm (w : World) (i : Fin w.n) : ℝ :=
  1 + ((w.extraPoles i).map Pole.residue).sum

def Result (w : World) : Prop :=
  ∀ i : Fin w.n, totalNorm w i = 0 ∧
    ∃ q ∈ w.extraPoles i, w.lightMass i < q.mass ∧ q.residue = -1 ∧
      ∀ p2 : ℝ, 0 ≤ p2 → 0 < pairProp (w.lightMass i) q p2
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH fails.** The English headline says "each partner has residue exactly -1". Result says less: some partner `q` has residue -1 (`∃ q ∈ extraPoles i, … q.residue = -1`). Other extra poles can have any residue, as long as all residues add up to zero. The body text ("There is a heavier partner pole…") matches Result, but the headline overclaims. The phrase "in a finite Lee–Wick theory" also hides how much was assumed: `PairUVFinite` requires that this one partner, by itself, cancels the light pole. That is a much stronger assumption than "the theory is finite".
- **FROM_WILD fails.** The unusual part of the hypothesis is that the partner pole sits in the upper half-plane (`0 < q.pos.im`, `PoleAt …`), which is what makes the theory acausal. The proof never uses it. The result comes only from the two finiteness clauses, and both are restatements:
  - `UVFinite` says `p·D(p) → 0`. For a finite sum of simple poles, `p·D(p) → 1 + Σ r_q`, a basic limit of rational functions. So `UVFinite` is the same statement as `totalNorm = 0`.
  - `PairUVFinite` says `p·(1/(p+m²) + r/(p+M²)) → 1 + r = 0`, so it is the same statement as `r = -1`.
  - Positivity: `1/(p²+m²) − 1/(p²+M²) > 0` when `m < M`. That is one line of algebra, using the mass ordering that was assumed.
  
  So the result is the finiteness assumption rewritten, plus a trivial inequality. Nothing depends on acausality, the wrong-sign pole position, or anything else particular to Lee–Wick physics.
- **NOVELTY: known.** Opposite-sign, equal-size residues giving 1/p⁴ falloff is the textbook Pauli–Villars / Lee–Wick partial-fraction identity: `1/((k²−m²)(k²−M²)) = (1/(M²−m²))·(1/(k²−m²) − 1/(k²−M²))`. It is stated in hep-th/0410248, and the 1/q⁴ falloff with a negative-norm ghost appears in arXiv:2411.00314. The Lee–Wick construction is commonly described as making Pauli–Villars regulators physical fields, for example in Anselmi, arXiv:2202.10483. I found no source that states the general sum rule `Σ residues = 0` word for word, but it is the standard Pauli–Villars regulator condition `Σ c_i = 0` and follows from elementary asymptotics.
- **Verdict:** not worth keeping. The headline overclaims, the acausal part of the hypothesis plays no role, and the content is a known identity.

Sources:
- [hep-th/0410248](https://pdf.arxiv.org/pdf/hep-th/0410248)
- [arXiv:2411.00314 Lee-Wick pseudo-electrodynamics](https://arxiv.org/pdf/2411.00314)
- [arXiv:2202.10483 Anselmi, Purely virtual particles vs Lee-Wick ghosts](https://arxiv.org/pdf/2202.10483)
- [arXiv:1210.8061 Lee-Wick phenomenology](https://arxiv.org/pdf/1210.8061)
- [arXiv:0704.1845 Grinstein–O'Connell–Wise](https://arxiv.org/abs/0704.1845)
