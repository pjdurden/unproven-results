# A Lee-Wick partner's residue is exactly -1, and all extra residues add up to -1

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [072-a-lee-wick-partner-s-residue-is-exactly-1-and-all-extra-resi-try1.lean](072-a-lee-wick-partner-s-residue-is-exactly-1-and-all-extra-resi-try1.lean)

## Result
In any world where the hypothesis holds, every species i has a partner pole q with these properties:
- it is heavier than the light state;
- its residue (the norm of the state) is exactly -1, not just some negative number;
- it sits exactly at `M + iΓ/2` with `Γ > 0`.

There is also a sum rule. The residues of **all** extra poles of species i add up to exactly -1. So any further poles beyond the Lee-Wick partner must have residues that add up to zero.

## How it follows from the hypothesis
1. `lim_frac`: for any constants `a` and `c`, `p · c/(p+a) → c` as `p → ∞`. The proof writes `p·c/(p+a) = c - c·a/(p+a)`, and the last term goes to 0.
2. `lim_list`: by induction on the list of extra poles, `p · Σ_q r_q/(p+M_q²) → Σ_q r_q`.
3. `pair_limit`: from step 1 twice, `p · D_pair(p) → 1 + r_q`.
4. `uv_limit`: from steps 1 and 2, `p · D(p) → 1 + Σ_q r_q`.
5. The hypothesis says the partner alone softens the light pole, so the limit in step 3 is 0. Limits are unique, so `1 + r_q = 0`, which gives `r_q = -1`.
6. The hypothesis says the full propagator is UV-finite, so the limit in step 4 is 0. By uniqueness again, `Σ_q r_q = -1`.
7. The hypothesis says `Im pos > 0`. The world axiom `|Im pos| = Γ/2` then becomes `Im pos = Γ/2`. Together with `Re pos = M`, this gives `pos = M + iΓ/2`.

## Why the hypothesis is needed
In the ordinary world with no extra poles, no partner exists, and the residue sum is 0, not -1. So the Result fails there. The size of the residue, -1, comes only from the claim that the wrong-sign partner cancels the light pole at large momentum. The sum rule comes only from the claim that the full propagator is UV-finite. The exact location on the upper side of the real axis comes only from the claim that the theory is acausal.

```lean
def Result (w : World) : Prop :=
  ∀ i : Fin w.n,
    (∃ q ∈ w.extraPoles i, w.lightMass i < q.mass ∧ q.residue = -1 ∧
        q.pos = ⟨q.mass, q.width / 2⟩ ∧ 0 < q.width) ∧
    ((w.extraPoles i).map Pole.residue).sum = -1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claims what Result says and nothing more: a heavier partner, a residue of exactly -1, a position of M + iΓ/2 with Γ > 0, and extra residues that sum to -1. The remark that any further poles must have residues summing to zero is a direct consequence of those statements, not an addition.
- **Not from the wild part.** Each part of Result comes from bookkeeping, not from the physics of the hypothesis:
  - **Residue = -1:** `PairUVFinite` is defined as p·(1/(p+m²) + r/(p+M²)) → 0. That limit equals 1 + r, so r = -1 is just a partial-fraction computation. This is the Pauli–Villars condition, and it was written into the hypothesis as a definition, not derived.
  - **Sum = -1:** The same computation applied to `UVFinite` gives the standard rule that the propagator falls off faster than 1/p² exactly when the residues sum to zero. That is textbook superconvergence / Pauli–Villars material.
  - **Position M + iΓ/2:** This is `0 < pos.im` combined with the modelling axiom |Im pos| = Γ/2 and Re pos = M. It just unpacks the hypothesis and the axioms.
  - **Acausality is unused.** `PoleAt`, the upper-half-plane singularity that carries the "effects before causes" claim, plays no part in deriving Result. The wild physics (acausality, solving the hierarchy problem) is decorative.
  - **Overall:** Result restates the finiteness conditions the hypothesis assumes.
- **Known.** The Lee–Wick propagator 1/(p²−m²) − 1/(p²−M²) is the defining form of the model: the partner has a residue equal and opposite to the light pole's, as in Pauli–Villars. This is in Lee–Wick 1969–70 and in Grinstein–O'Connell–Wise. Sum rules for Lee–Wick residues also appear in the ghost-field literature, for example PTEP 2024 and arXiv 2605.29047.
- **Search:** "Lee-Wick propagator … residue sum rule Pauli-Villars". Relevant sources:
  - [The Lee Wick Standard Model, arXiv 0908.3872](https://arxiv.org/pdf/0908.3872)
  - [Purely virtual particles versus Lee-Wick ghosts, arXiv 2202.10483](https://arxiv.org/pdf/2202.10483)
  - [Asymptotic Quantum Dynamics of Ghost Fields, arXiv 2605.29047](https://arxiv.org/pdf/2605.29047)
  - [PTEP ptae053](https://scoap3-prod-backend.s3.cern.ch/media/files/85217/10.1093/ptep/ptae053.pdf)
  - [Phenomenological Aspects of Lee-Wick QED, arXiv 2406.16699](https://arxiv.org/pdf/2406.16699)
- **Verdict:** Not worth keeping.
