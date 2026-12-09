# Lee–Wick UV finiteness forces a unit-strength ghost and zero total spectral weight

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [072-lee-wick-uv-finiteness-forces-a-unit-strength-ghost-and-zero-try1.lean](072-lee-wick-uv-finiteness-forces-a-unit-strength-ghost-and-zero-try1.lean)

## Result
Suppose every species has a Lee–Wick partner as the Hypothesis describes. Then for every species:

1. **The residues sum to zero.** The residue `+1` of the light pole plus the residues of all extra poles add up to exactly zero. The field's total spectral weight vanishes.
2. **The partner is an exact ghost.** There is a partner pole, heavier than the light state, whose residue is exactly `-1`. Its norm is the exact negative of the light state's.

The Hypothesis only says the partner's residue is negative and that some large-momentum limits vanish. It never says how negative the residue is. The value `-1` and the zero-sum rule come out of those limits.

## How it follows from the hypothesis
1. **Lemma `tend_one`.** For any constants `c` and `r`, `p · r/(p + c) → r` as `p → ∞`. Proof: rewrite it as `r - r·c/(p + c)`. The second term goes to 0 because `p + c` goes to infinity.
2. **Lemma `tend_list`.** Apply step 1 to each term of the extra-pole sum and induct on the list. This gives `p · Σ_q r_q/(p + M_q²) → Σ_q r_q`.
3. **Sum rule.** Steps 1 and 2 (light pole with `r = 1`) give `p · D(p) → 1 + Σ_q r_q`. The Hypothesis says `UVFinite`, which means `p · D(p) → 0`. Limits in ℝ are unique, so `1 + Σ_q r_q = 0`.
4. **Exact ghost.** For the partner `q` the Hypothesis provides, step 1 applied twice gives `p · D_pair(p) → 1 + r_q`. `PairUVFinite` says this limit is 0. Uniqueness of limits gives `r_q = -1`. The Hypothesis also gives `m < M_q`, which supplies the "heavier" part.

## Why the hypothesis is needed
Take an ordinary world with one species and no extra poles. Its only residue is `1`, so the residues sum to `1`, not `0`. That world also has no ghost. So `Result` fails there, and the Lean theorem `needs` proves this.

What forces the exact cancellation is the claim that the theory is finite. That claim makes the propagator fall off faster than `1/p²`. The coefficient of the `1/p²` term is the total residue, so it must vanish. The claim that the partner alone does the softening then fixes the partner's residue at exactly `-1`.

```lean
/-- Lee–Wick consequence: total spectral weight (light residue `1` plus all extra residues)
vanishes, and there is a heavier partner with residue exactly `-1` (an exact unit ghost). -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, 1 + ((w.extraPoles i).map Pole.residue).sum = 0 ∧
    ∃ q ∈ w.extraPoles i, q.residue = -1 ∧ w.lightMass i < q.mass
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English states two things for every species, and both are what `Result` says: the residues sum to zero (1 + Σ r_q = 0), and there is a heavier partner with residue exactly −1. The English adds nothing beyond that. The wording "forces a unit-strength ghost" is fair, because the derivation does force it.
- **The wild part is not used.** The wild content of the hypothesis is the pole in the upper half-plane (0 < pos.im, `PoleAt`), i.e. microscopic acausality. The derivation never touches it, and it doesn't use `width > 0` or `residue < 0` either. Only two hypotheses do any work, `UVFinite` and `PairUVFinite`, and they are just the conditions p·D(p) → 0 written as limits. Since p·Σ r/(p+M²) → Σ r by elementary algebra, `UVFinite` amounts to 1 + Σ r_q = 0, which is the sum rule itself. `PairUVFinite` is defined as "the light pole plus this one partner falls off like 1/p⁴", and that is the same statement as r_q = −1. So `Result` restates the finiteness assumptions in other words. It is the textbook Pauli–Villars / superconvergence condition (a propagator falling off faster than 1/p² needs total spectral weight zero) and is unrelated to "effects before causes". Even the "exact −1" is built in: the definition only checks the pair, so it puts the whole cancellation on one pole. Acausality, Lee–Wick, and the hierarchy problem have no bearing on the result.
- **Already known.** Lee–Wick propagators fall off as 1/q⁴, and the residues of the pole pair obey a normalization sum rule ([arXiv:1812.03603](https://arxiv.org/pdf/1812.03603)). This is the residue/spectral sum rule that Pauli–Villars-like cancellation requires. Lee–Wick fields work like dynamical Pauli–Villars regulators ([PRD 99 065017 / par.nsf.gov](https://par.nsf.gov/servlets/purl/10098230)); in this setup the transverse photon falls off as 1/(p²)², as with Pauli–Villars ([arXiv:2202.10483](https://arxiv.org/pdf/2202.10483)); and there is a related residue sum rule Z + Z* = 1 + C ([arXiv:2605.29047](https://arxiv.org/pdf/2605.29047)). Ghost poles having negative residue and a width of the opposite sign is standard ([arXiv:2111.11570](https://arxiv.org/pdf/2111.11570)). In the original Grinstein–O'Connell–Wise model the propagator is 1/p² − 1/(p² − M²), so the −1 residue is there from the start ([arXiv:0704.1845](https://arxiv.org/abs/0704.1845)). Search used: "Lee-Wick propagator ghost residue -1 spectral sum rule Pauli-Villars cancellation 1/p^4".
- **Verdict:** not worth keeping. It is correct, but it is circular: the result is the finiteness assumption rewritten, and the wild hypothesis is decoration.
