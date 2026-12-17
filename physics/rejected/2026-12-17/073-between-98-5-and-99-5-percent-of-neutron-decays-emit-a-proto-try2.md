# Between 98.5 and 99.5 percent of neutron decays emit a proton

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [073-between-98-5-and-99-5-percent-of-neutron-decays-emit-a-proto-try2.lean](073-between-98-5-and-99-5-percent-of-neutron-decays-emit-a-proto-try2.lean)

## Result
In every World where about one percent of neutron decays are dark, the proton yield lies in the half-open interval (197/200, 199/200]. The proton yield is the share of free-neutron decays whose final state contains a proton, protonRate / totalRate. So the yield is above 98.5 percent and at most 99.5 percent.

The lower bound is the hard part. The hypothesis limits the rate of only one kind of decay: one with a dark particle and no proton. It says nothing directly about other proton-free decays, such as a fully visible channel with no proton or a channel with a visible antibaryon. To turn that limit into a lower bound on the proton yield, you must show that every proton-free decay with a positive rate is dark. Four parts of the model are needed for that step: energy conservation, nonnegative masses, baryon conservation in visible decays, and the proton being the only light visible baryon. The resulting accounting identity is exact, and it gives the bound in both directions. The converse also holds, so the Result is equivalent to the Hypothesis.

## How it follows from the hypothesis
1. **Every proton-free decay with a positive rate is dark (`split`).** Take a channel s with no proton and a positive rate, and suppose every product were visible. Baryon conservation makes the baryon numbers sum to 1. So by `sum_nonpos_aux`, some product i has positive baryon number. Masses are nonnegative and their sum is below the neutron mass, so the mass of i is below the neutron mass. Then `light_baryon` forces i to be the proton, which contradicts the assumption. So s has a dark product, and since it has no proton it is a `DarkDecay`. For every channel, then, rate = (proton part) + (dark part).
2. **Summability (`ind_summable`).** Each rate restricted by an indicator is nonnegative and no larger than the rate, so it is summable.
3. **Exact accounting (`accounting`).** Summing step 1 over all channels gives protonRate + darkRate = totalRate.
4. **Yield identity (`yield`).** Whenever totalRate is nonzero, protonRate/totalRate = 1 − darkBranching.
5. **The total rate is positive.** If totalRate were 0, the dark branching would be 0. That contradicts the lower bound 1/200.
6. **Conclusion (`main`).** From 1/200 ≤ darkBranching < 3/200 and step 4, the proton yield lies in (197/200, 199/200].
7. **Converse (`reverse`).** The Result forces totalRate ≠ 0, and step 4 turns it back into the Hypothesis.

## Why the hypothesis is needed
In the sample world with no dark decays (b = 0), every decay is ordinary beta decay. The proton yield there is exactly 1, which breaks the upper bound of 199/200. The yield's upper bound comes from the dark branching's lower bound, and the yield's lower bound comes from the dark branching's upper bound. Both halves of "about one percent" are therefore used, and by `reverse` the Result is equivalent to the Hypothesis.

```lean
/-- The fraction of free-neutron decays whose final state contains a proton lies in
(98.5%, 99.5%]. -/
def Result (w : World) : Prop :=
  197 / 200 < w.protonRate / w.totalRate ∧ w.protonRate / w.totalRate ≤ 199 / 200
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The headline says "between 98.5 and 99.5 percent", and the body correctly gives the half-open interval (197/200, 199/200]. That matches `Result`. "Emit a proton" is a fair reading of "the final state contains a proton". The English claims nothing beyond the Lean statement.

**FROM_WILD: NO.** The Result restates the Hypothesis. It is not a consequence of it.
- **It's just the complement.** The model's own assumptions force every proton-free decay with a positive rate to be dark. Those assumptions are energy conservation, nonnegative masses, baryon conservation in visible decays, and the proton being the only light visible baryon. So `protonRate + darkRate = totalRate`, and the proton yield is exactly `1 − darkBranching`. The interval (197/200, 199/200] is just [1/200, 3/200) turned around.
- **The writeup proves the converse itself.** `reverse` shows the Result is equivalent to the Hypothesis. An equivalent statement is a restatement, which is grounds for NO by your criteria.
- **The only work is bookkeeping.** The nontrivial step, "no visible proton-free channel", comes from assumptions added to the `World` structure. It does not come from the claim that neutrons decay into the dark. Summability and dividing by `totalRate` are standard mathematics.
- **The physics consequence it claims to capture isn't in the Lean.** The interesting idea is that beam and bottle lifetimes disagree by that fraction. `beamLifetime` and `bottleLifetime` are defined but never appear in `Result`. Even if they did, `τ_beam/τ_bottle = 1/(1−Br)` follows trivially from the same identity.

**NOVELTY: KNOWN.** This is the founding premise of Fornal and Grinstein (2018). Beam experiments count protons, so they see only the share of decays that produce a proton. A dark branching of about 1% therefore means a proton branching of about 99%. The paper states this directly as Br(n → p + anything) ≈ 99% next to about 1% dark. Fornal's 2023 review repeats it and notes that nuclear dark-decay limits now put pressure on a generic 1% dark branching.

Search: "Fornal Grinstein neutron dark decay branching fraction 1% beam lifetime proton branching ratio 99%".

**Verdict:** not worth keeping. It's a correct but tautological complement of the hypothesis, and the physics is well known.

Sources:
- [arXiv:1801.01124 ,  Dark Matter Interpretation of the Neutron Decay Anomaly](https://arxiv.org/pdf/1801.01124.pdf)
- [arXiv:1801.01124v2](https://arxiv.org/pdf/1801.01124v2)
- [ar5iv 1801.01124](https://ar5iv.arxiv.org/html/1801.01124)
- [OSTI record](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [arXiv:1810.00862 ,  Neutron Lifetime Discrepancy as a Sign of a Dark Sector?](https://arxiv.org/pdf/1810.00862)
- [arXiv:1811.03086 ,  Dark Side of the Neutron?](https://arxiv.org/pdf/1811.03086)
- [arXiv:2306.11349 ,  Fornal review](https://web3.arxiv.org/pdf/2306.11349)
