# Lee-Wick sum rule: the acausal partner has residue exactly −1 and all extra residues sum to −1

- Hypothesis: #72 Effects precede causes at LHC scale ([file](../../hypotheses/072-effects-precede-causes-at-lhc-scale.md), [Lean](../../formal/H072.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [072-lee-wick-sum-rule-the-acausal-partner-has-residue-exactly-1-try3.lean](072-lee-wick-sum-rule-the-acausal-partner-has-residue-exactly-1-try3.lean)

## Result
Take a world that satisfies the Lee-Wick hypothesis, and any species in it. Then:

1. **Sum rule.** The residues of all the extra poles of that species add up to exactly −1. So the light pole's unit positive norm is cancelled in total by the negative norm of the extra states. In energy-plane terms, the propagator has zero total residue, so it falls off like 1/E² rather than 1/E.
2. **Exact partner residue.** The heavy partner pole that sits in the upper half energy plane (the acausal one) has residue exactly −1. This holds for every pair of masses and every width. Together with (1), the remaining extra poles must carry zero net norm.

## How it follows from the hypothesis
1. **One pole's contribution at large momentum.** For any constants r and c, p·r/(p+c) → r as p → ∞. For p > −c, this term equals r − rc/(p+c), and rc/(p+c) → 0. (Lemma `tend_res`.)
2. **The whole list of extra poles.** By induction on the list, p·Σ_q r_q/(p+M_q²) → Σ_q r_q. (Lemma `tend_list`.)
3. **Full propagator limit.** Combining steps 1 and 2, p·D(p) → 1 + Σ_q r_q. (Lemma `prop_limit`.)
4. **Sum rule.** The hypothesis says the full propagator is UV-finite, i.e. p·D(p) → 0. Limits are unique, so 1 + Σ r_q = 0, which gives Σ r_q = −1. (Lemma `sum_rule`.)
5. **Partner residue.** The hypothesis also says the light pole plus the partner alone is UV-finite. Step 1 applied twice gives p·D_pair(p) → 1 + r_partner. By uniqueness of limits again, r_partner = −1. (Lemma `partner_res`.)
6. The mass ordering and the Im > 0 position of that same partner are carried along. This shows the pole with residue exactly −1 is the acausal, upper-half-plane one. (`main`.)

## Why the hypothesis is needed
In an ordinary world with no extra poles (`plainWorld`), the sum of extra residues is 0, not −1, so Result fails (`needs`). A world can also have a negative-norm partner whose residue is not exactly −1, or one that is not in the upper half-plane. Nothing about the residue's value is fixed until the finiteness claims force cancellation against the light pole: the partner alone (step 5) and the whole spectrum (step 4). The wrong-sign, unit-norm structure is therefore a consequence of the Lee-Wick finiteness claims, not an extra input.

```lean
/-- Total residue (norm) carried by the extra poles of species `i`. -/
def resSum (w : World) (i : Fin w.n) : ℝ :=
  ((w.extraPoles i).map (fun q => q.residue)).sum

/-- Lee-Wick sum rule: the extra poles of every species carry total residue exactly `-1`,
and there is a heavier, upper-half-plane (acausal) pole whose residue is exactly `-1`. -/
def Result (w : World) : Prop :=
  ∀ i : Fin w.n, resSum w i = -1 ∧
    ∃ q ∈ w.extraPoles i, w.lightMass i < q.mass ∧ q.residue = -1 ∧ 0 < q.pos.im
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says more than `Result` does. It claims "the propagator has zero total residue, so it falls off like 1/E² rather than 1/E" in the energy plane. `Result` says nothing about `energyPropagator` or its decay in E. The step from finiteness in the Euclidean p² variable to 1/E² decay in the energy plane is not formalised. The English also claims "the remaining extra poles must carry zero net norm". That is a corollary of the two conjuncts, not part of `Result`. The rest does match: Σ r_q = −1, plus a partner with residue −1 that is heavier and has Im > 0.
- **FROM_WILD.** The wild part of the hypothesis is the acausality: the partner sits in the upper half-plane and `PoleAt` holds. The proof never uses it. The `0 < q.pos.im` conjunct and the mass ordering are just copied into `Result`. The content comes only from the finiteness clauses, through an elementary limit: p·r/(p+c) → r, so p·D → 1 + Σr, and uniqueness of limits gives the residues.
  - `PairUVFinite` says "light pole plus this one partner alone is UV-finite". It is r_partner = −1 in disguise, so conjunct 2 of `Result` is a restatement of the hypothesis.
  - Conjunct 1 is the textbook Pauli–Villars regulator condition: the coefficients must sum to zero so the 1/p² terms cancel. That is known mathematics about partial fractions, not a consequence of Lee–Wick acausality.
  - Nothing about causality, half-planes or widths does any work in the proof.
- **NOVELTY.** That the Lee–Wick/Pauli–Villars partner has residue −1 is standard. The Lee–Wick propagator 1/(p²−m²) − 1/(p²−M²) has residues +1 and −1 by construction, and this is the Pauli–Villars structure Lee and Wick promoted to a physical field. A ghost residue sum rule also appears in recent work. Search used: "Lee-Wick propagator … Pauli-Villars residue -1 sum rule".
  - https://arxiv.org/abs/0704.1845
  - [The Lee Wick Standard Model, arXiv:0908.3872](https://arxiv.org/pdf/0908.3872)
  - [arXiv:1403.3132 (Pauli–Villars regulator promoted to a degree of freedom)](https://www.arxiv.org/pdf/1403.3132)
  - [Purely virtual particles vs Lee-Wick ghosts / physical Pauli-Villars fields, arXiv:2202.10483](https://arxiv.org/pdf/2202.10483)
  - [Asymptotic Quantum Dynamics of Ghost Fields, arXiv:2605.29047 (ghost residue sum rule)](https://arxiv.org/pdf/2605.29047)
- **Verdict:** not worth keeping. It is a partial-fraction limit lemma with the acausal claims attached but unused.
