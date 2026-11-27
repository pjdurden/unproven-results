# Lee-Wick finiteness forces the acausal partner to have norm exactly -1 and all poles to have total norm zero

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [072-lee-wick-finiteness-forces-the-acausal-partner-to-have-norm-try3.lean](072-lee-wick-finiteness-forces-the-acausal-partner-to-have-norm-try3.lean)

## Result
For every species in a world satisfying the hypothesis:

1. **Norm sum rule.** Add the residues of all extra poles. The total is exactly -1. Counting the light pole's +1, the norms of all states in the propagator add up to zero.
2. **Exact ghost norm.** Some extra pole has residue exactly -1. That pole is acausal (it lies in the upper half-plane, `Im pos > 0`). It is heavier than the light pole, with `M² - m² > 0`.
3. **Faster falloff.** The light pole and this partner together fall off like `(M² - m²)/p⁴`. In Lean: `p⁴ · D_pair(p²) → M² - m²`, where `p⁴` means `(p²)²`.

The hypothesis says only that the partner's residue is negative. The finiteness conditions fix its exact value and force the global sum rule.

## How it follows from the hypothesis
1. `tend_frac`: if `a ≥ 0`, then `p/(p+a) → 1` as `p → ∞`. Write it as `1 - a/(p+a)`.
2. `tend_list`: for any list of poles, `p · Σ r_q/(p+M_q²) → Σ r_q`. The proof is by induction on the list, using step 1 for each term.
3. `tend_prop`: `p · D(p) → 1 + Σ r_q` for the full propagator. The light pole adds 1.
4. `tend_pair`: `p · D_pair(p) → 1 + r` for the light pole together with one partner.
5. Limits are unique. So the hypothesis's `UVFinite` (the limit is 0) gives `1 + Σ r_q = 0`. Its `PairUVFinite` gives `r = -1` for the partner.
6. `tend_quartic`: if `r = -1`, then `p²·D_pair(p) = (M²-m²)·(p/(p+m²))·(p/(p+M²))` for `p > 0`, which tends to `M² - m²`.
7. From `0 < m < M` we get `M² - m² > 0`. The partner's `Im pos > 0` comes straight from the hypothesis.

## Why the hypothesis is needed
In `plainWorld` (one species, no extra poles) the sum of extra residues is `0`, not `-1`, so `Result` fails. Two parts of the hypothesis drive the result:
- The finiteness clauses (`UVFinite`, `PairUVFinite`) turn "residue < 0" into the exact value `-1` and give the global sum rule.
- The ordering `m < M` gives the positive `1/p⁴` coefficient.

```lean
/-- For every species: the extra poles' residues sum to exactly `-1` (total norm zero once the
light pole's `+1` is counted), and some acausal partner has residue exactly `-1`, is heavier than
the light pole, and together with it gives the `(M² - m²)/p⁴` falloff. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, ((w.extraPoles i).map Pole.residue).sum = -1 ∧
    ∃ q ∈ w.extraPoles i, q.residue = -1 ∧ 0 < q.pos.im ∧
      0 < q.mass ^ 2 - w.lightMass i ^ 2 ∧
      Filter.Tendsto (fun p2 => p2 ^ 2 * pairProp (w.lightMass i) q p2) Filter.atTop
        (nhds (q.mass ^ 2 - w.lightMass i ^ 2))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says what `Result` says and nothing more. Part 1 is the sum of extra residues being −1, which gives zero total norm once you add the light pole's +1. Part 2 is a partner with residue exactly −1, `Im pos > 0` and `M² − m² > 0`. Part 3 is `p⁴·D_pair → M² − m²`. "Heavier" is encoded as `M² − m² > 0`, which is the same thing here because both masses are positive.
- **FROM_WILD, no.** The result follows from elementary asymptotics of a sum of simple poles, not from the wild part of the hypothesis.
  - `p·Σ rᵢ/(p + Mᵢ²) → Σ rᵢ`. So `UVFinite` (`p·D → 0`) simply means `1 + Σ r = 0`, and `PairUVFinite` simply means `1 + r = 0`. The toy definition of finiteness already contains the "exact −1" and the "sum rule"; neither is discovered.
  - The `1/p⁴` coefficient is just partial-fraction algebra: `1/(p+m²) − 1/(p+M²) = (M² − m²)/((p+m²)(p+M²))`.
  - The acausal content is decorative. `0 < q.pos.im` is copied unchanged from the hypothesis. `PoleAt`, the width and the complex pole position play no part in deriving anything. `m < M` is also copied.
  - Remove the acausality, so the ghost sits at `M − iΓ/2`, and every non-copied part of the result still holds. The wild claim that effects come before causes does no work.
  - What remains is the standard Pauli–Villars / Lee–Wick condition: the residues must cancel at order `1/p²` for the propagator to fall faster.
- **NOVELTY, known.** This is textbook Pauli–Villars regularisation, and it is how Lee–Wick models are set up from the start. One search covered it:
  - Donoghue and Menezes write the Lee–Wick propagator as the difference of two poles with the heavy residue of opposite sign. They state that it falls like `1/q⁴` and that a normalisation sum rule must hold for this to happen.
  - Anselmi presents Lee–Wick ghosts as physical Pauli–Villars fields with the same cancellation.
  - The original GOW paper (0704.1845) builds the model on exactly this `1/p⁴` partner propagator.
- **Verdict.** Not worth keeping. The result is the defining property of a Pauli–Villars subtraction written as a Lean theorem, and the acausal claim it is supposed to rest on is never used.
- **Search:** "Lee-Wick propagator 1/(p^2-m^2) - 1/(p^2-M^2) falls as 1/p^4 residue sum rule Pauli-Villars".

Sources:
- [Massive poles in Lee-Wick quantum field theory (Donoghue & Menezes)](https://arxiv.org/pdf/1812.03603)
- [Purely virtual particles versus Lee-Wick ghosts: physical Pauli-Villars fields (Anselmi)](https://arxiv.org/pdf/2202.10483)
- [Grinstein, O'Connell, Wise, The Lee-Wick Standard Model (0704.1845)](https://web3.arxiv.org/pdf/0704.1845)
- [Lee-Wick Standard Model review](https://arxiv.org/pdf/0908.3872)
- [Phenomenological Aspects of Lee-Wick QED](https://arxiv.org/pdf/2406.16699)
