# A UV-finite Lee–Wick partner has residue exactly −1, and all extra residues sum to −1

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [072-a-uv-finite-lee-wick-partner-has-residue-exactly-1-and-all-e-try3.lean](072-a-uv-finite-lee-wick-partner-has-residue-exactly-1-and-all-e-try3.lean)

## Result
Take any world that satisfies the Lee–Wick hypothesis. Then every species has a partner pole that is heavier than its light pole and has residue **exactly −1**: its negative norm is exactly the light particle's norm with the sign flipped. Also, the residues of all extra poles of that species sum to exactly −1. Put another way, the total spectral weight (light pole plus every extra pole) is zero. So once the ghost is accounted for, any other heavy states must have norms that cancel to zero overall.

The hypothesis only asks for a residue that is negative, of any size, and for propagators that soften in the UV. It does not say how large the residue is or what the residues sum to. Both exact values follow from the asymptotics.

## How it follows from the hypothesis
1. For any constants `a` and `r`, `p · r/(p + a) → r` as `p → ∞`. Write it as `r·(1 − a/(p+a))` for large `p`, and use `a/(p+a) → 0`. (Lemma `tend_one`.)
2. Induct on the list of extra poles: `p · Σ_q r_q/(p + M_q²) → Σ_q r_q`. (Lemma `tend_list`.)
3. By step 1, `p · pairProp m q p → 1 + r_q`. By steps 1 and 2, `p · D(p) → 1 + Σ_q r_q`. (Lemmas `tend_pair` and `tend_prop`.)
4. The hypothesis gives `PairUVFinite`, so the same function also tends to 0. Limits are unique, so `1 + r_q = 0`, which means `r_q = −1`. The mass ordering `m < M_q` comes straight from the hypothesis.
5. The hypothesis also gives `UVFinite`. Uniqueness of limits gives `1 + Σ r_q = 0`, which is the sum rule.

## Why the hypothesis is needed
In an ordinary world with no partner poles (`plainWorld`), the sum of extra residues is the empty sum, 0, not −1, so `Result` fails. The exact value −1 comes from the finiteness part of the Lee–Wick claim (the partner must cancel the light pole's `1/p²` tail, and so must the full propagator). The sign condition alone could not fix a size. A world with a negative-residue pole of residue −2 that is not UV-finite also violates `Result`.

```lean
/-- Every species has a heavier partner whose residue is exactly `-1`,
and the residues of all extra poles sum to exactly `-1` (zero total spectral weight). -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n,
    (∃ q ∈ w.extraPoles i, w.lightMass i < q.mass ∧ q.residue = -1) ∧
    ((w.extraPoles i).map Pole.residue).sum = -1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says what `Result` says: each species has a heavier extra pole with residue −1, and the extra residues sum to −1, so the total weight is zero. The remarks about `plainWorld` and a residue −2 counterexample are commentary, not part of the claim.
- **Why FROM_WILD is NO.** The wild part of the Lee–Wick claim is the pole in the upper half-plane, i.e. microscopic acausality. `Result` never uses it: not `0 < q.pos.im`, not `PoleAt`, not `energyPropagator`, and not `0 < q.width`. It needs only two pieces of the hypothesis:
  - `PairUVFinite` and `UVFinite`. These are written as `p·D(p) → 0` for a finite sum of terms of the form r/(p+M²). That limit is always 1 + Σr, so "UV-finite" here is the same statement as "residues sum to −1". The proof is just evaluating a limit of a rational function and using that limits are unique.
  - The mass and existence conditions, which `Result` copies straight from the hypothesis.

  So `Result` is the definition of finiteness restated, not a consequence of anything wild. The size −1 is also forced by the modelling choices: the light pole's residue is fixed at +1, and the poles are pure 1/(p²+M²) terms with real residues. Any normalisation of the light pole would give "minus that number" instead.
- **Known physics.** That a 1/p⁴-softened propagator splits as 1/(p²+m²) − 1/(p²+M²), with a ghost residue equal and opposite to the normal one, is textbook. It is the Pauli–Villars subtraction and the standard partial-fraction form of higher-derivative propagators. The sum rule "total spectral weight = 0" is the standard superconvergence condition for higher-derivative and Lee–Wick theories. Grinstein–O'Connell–Wise (arXiv:0704.1845) write the LW propagator exactly as 1/p² − 1/(p²−M²). Recent papers state the same kind of residue sum rule for complex ghost pairs (e.g. Z + Z* = 1 + C).
- **Verdict:** not worth keeping. It's an elementary restatement of the finiteness assumption, the acausal content is unused decoration, and the result is well known.

Sources:
- [Grinstein, O'Connell, Wise ,  arXiv:0704.1845](https://arxiv.org/abs/0704.1845)
- [Asymptotic Quantum Dynamics of Ghost Fields (sum rule Z+Z* = 1+C)](https://arxiv.org/pdf/2605.29047)
- [Complex poles and spectral function of Yang-Mills theory (sum rule 2 Re Z + ∫ρ = 0)](https://arxiv.org/pdf/1812.03116)
- [Fakeons and Lee-Wick Models](https://arxiv.org/pdf/1801.00915)
- [A new formulation of Lee-Wick quantum field theory](https://arxiv.org/pdf/1703.04584)
- [Superrenormalizable quantum gravity with complex ghosts](https://arxiv.org/pdf/1512.07600)
