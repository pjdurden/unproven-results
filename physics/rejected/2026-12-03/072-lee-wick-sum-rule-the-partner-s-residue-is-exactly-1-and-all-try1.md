# Lee–Wick sum rule: the partner's residue is exactly −1 and all extra residues add up to −1

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [072-lee-wick-sum-rule-the-partner-s-residue-is-exactly-1-and-all-try1.lean](072-lee-wick-sum-rule-the-partner-s-residue-is-exactly-1-and-all-try1.lean)

## Result
For every species in a Lee–Wick world, two things hold:

1. **A residue sum rule.** Add up the residues of all extra poles of the propagator. The total is exactly −1, so including the light pole's +1, the residues sum to zero. However many extra poles there are and wherever they sit, their total norm exactly cancels the ordinary particle.
2. **An exact ghost norm.** Some extra pole has residue exactly −1 and sits in the upper half energy plane. So the acausal partner is not just "some negative-norm state": its norm is pinned to minus that of the light state.

The hypothesis only requires the partner's residue to be negative and the propagator to fall off faster than 1/p². It does not give either number. Both come from evaluating the UV limits.

## How it follows from the hypothesis
1. `tend_one`: for any constants c and r, p·r/(p+c) tends to r as p → ∞. To see this, write it as r·(1 − c/(p+c)) for p > −c. The term c/(p+c) goes to 0 because p+c → ∞.
2. `list_tend`: by induction on the list of extra poles, p·Σ_q r_q/(p+M_q²) tends to Σ_q r_q.
3. `prop_tend`: adding the light pole's term to step 2 gives p·D(p) → 1 + Σ_q r_q.
4. `pair_tend`: the same argument for the light pole plus one partner gives p·D_pair(p) → 1 + r_q.
5. `main`: the hypothesis gives `UVFinite`, meaning p·D(p) → 0. Limits are unique, so 1 + Σ r_q = 0 and the residue sum is −1. The hypothesis also gives a partner q with `PairUVFinite` and Im pos > 0. The same uniqueness gives 1 + r_q = 0, so r_q = −1, and that q lies in the upper half-plane.

## Why the hypothesis is needed
In `plainWorld` (one species, no extra poles) the residue sum is 0, not −1, so `Result` fails there. Without the wrong-sign, UV-cancelling partner nothing forces the sum rule. The exact value −1 comes from requiring finiteness: being negative or acausal alone would allow any residue below 0.

```lean
/-- Sum of the residues of all extra poles of species `i`. -/
def residueSum (w : World) (i : Fin w.n) : ℝ :=
  ((w.extraPoles i).map Pole.residue).sum

/-- Residue sum rule plus an exactly unit-norm ghost in the upper half energy plane. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, residueSum w i = -1 ∧
    ∃ q ∈ w.extraPoles i, q.residue = -1 ∧ 0 < q.pos.im
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what `Result` says: for every species, the extra-pole residues sum to −1, and some extra pole has residue exactly −1 with Im pos > 0. The phrases "the light pole's +1 makes the total zero" and "its norm is pinned to minus that of the light state" restate the same thing. They add nothing new.
- **From wild: no.** None of the wild part does any work.
  - The acausal ingredient (0 < q.pos.im) is copied straight from the hypothesis into `Result`. That use is decorative. `PoleAt`, the wrong sign, the width and the mass ordering are never used.
  - The residue sum = −1 comes only from `UVFinite`, defined as p·D(p) → 0. For a finite sum of simple poles, p·D(p) tends to 1 + Σ r_q. So that condition is the same thing as 1 + Σ r = 0, and the "sum rule" just unpacks the definition.
  - r_q = −1 comes the same way from `PairUVFinite`. The hypothesis already says the partner "by itself cancels the light pole's UV behaviour", and with one heavy pole that means r_q = −1. It is a near-restatement.
  - So the proof is limit uniqueness applied to a rational function: known mathematics applied to finiteness conditions that were built in by hand. Acausality and the hierarchy-problem content play no part. In particular, nothing here shows that finiteness forces the upper half-plane or the reverse.
- **Novelty: known.**
  - The Lee–Wick / Pauli–Villars-type propagator 1/(p²+m²) − 1/(p²+M²), with a residue −1 ghost, is the textbook form.
  - The residue normalization sum rule that comes from 1/q⁴ falloff is stated outright, e.g. by Donoghue & Menezes (arXiv 1812.03603): since each component of the Lehmann representation falls off as 1/q² and the full propagator falls off as 1/q⁴, the residues must satisfy a normalization sum rule.
  - The ghost norm of −1 also appears in the PTEP 2024 "Lee-Wick's complex ghost" paper.
  - Searched: "Lee-Wick propagator residue sum rule negative norm partner residue -1 superconvergence Pauli-Villars".
- **Verdict: not worth keeping.** It restates the hypothesis's own finiteness definitions, carries the acausality through unused, and gives the standard result.

Sources:
- [Massive poles in Lee-Wick quantum field theory (arXiv 1812.03603)](https://arxiv.org/pdf/1812.03603)
- [Abstract page, arXiv 1812.03603v2](https://arxiv.org/abs/1812.03603v2)
- [The Lee Wick Standard Model (arXiv 0908.3872)](https://arxiv.org/pdf/0908.3872)
- [PTEP ptae053 (Lee-Wick complex ghost)](https://scoap3-prod-backend.s3.cern.ch/media/files/85217/10.1093/ptep/ptae053.pdf)
- [arXiv 1908.02416](https://arxiv.org/pdf/1908.02416)
- [Generalized unitarity method for unstable particles (arXiv 2111.11570)](https://arxiv.org/pdf/2111.11570)
- [arXiv 2512.16955](https://arxiv.org/pdf/2512.16955)
