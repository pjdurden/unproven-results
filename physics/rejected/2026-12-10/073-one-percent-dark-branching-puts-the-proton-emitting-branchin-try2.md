# One percent dark branching puts the proton-emitting branching fraction at 99 percent

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [073-one-percent-dark-branching-puts-the-proton-emitting-branchin-try2.lean](073-one-percent-dark-branching-puts-the-proton-emitting-branchin-try2.lean)

## Result
Assume about one percent of free-neutron decays are dark, meaning the dark branching fraction lies in [1/200, 3/200). Then the fraction of neutron decays whose final state contains a proton, protonRate / totalRate, lies in (197/200, 199/200]. Rounded to the nearest percent, it is exactly 99 percent.

This is not just "one minus the hypothesis". It relies on a fact that is not built into the model: every decay channel with nonzero rate is either proton-emitting or dark. No third kind of channel can exist, such as a visible channel without a proton, or an invisible channel with no dark particle. Because of this, the 3/200 upper bound on dark decays turns into a 197/200 lower bound on proton emission. The converse also holds. A proton-emitting fraction that rounds to 99 percent forces the dark fraction to round to 1 percent.

## How it follows from the hypothesis
1. (`exists_pos_of_sum_one`) If a multiset of integers sums to 1, then at least one of its entries is positive.
2. (`sum_map_nonneg'`, `le_sum_map'`) Masses are nonnegative. So the mass of any single product is at most the total mass of the final state.
3. (`proton_or_dark`) Take a channel with positive rate and no proton. Suppose it had no dark product. Then baryon number conservation makes its baryon numbers sum to 1, so by step 1 some visible product has positive baryon number. By step 2 and energy conservation, that product is lighter than the neutron. Because the proton is the only visible baryon lighter than the neutron, the product must be a proton, which is a contradiction. So the channel is a dark decay.
4. (`rate_split`) For each final state s: rate(s) = (proton indicator)(s) + (dark indicator)(s). The two classes never overlap, because a dark decay by definition contains no proton. Step 3 shows they cover every channel with positive rate.
5. (`ind_summable`, `rate_partition`) Both indicator series are summable, since they sit between 0 and the rate. Adding the sums gives protonRate + darkRate = totalRate.
6. (`branching_sum`) Whenever totalRate ≠ 0, the proton branching fraction equals 1 minus the dark branching fraction.
7. (`main`) The lower bound 1/200 makes the dark branching nonzero, so totalRate ≠ 0. Then step 6 and both hypothesis bounds give 197/200 < proton fraction ≤ 199/200.
8. (`reverse`) Run the same argument backwards. A proton fraction above 197/200 forces totalRate ≠ 0, and step 6 then gives back both hypothesis bounds.

## Why the hypothesis is needed
In the sample world with zero dark branching, the only channel is ordinary beta decay. Its proton-emitting fraction is 1, which is above 199/200, so the Result fails (`needs`). Both bounds of the hypothesis matter. The 1/200 lower bound gives the 199/200 upper bound on proton emission. The 3/200 upper bound gives the 197/200 lower bound, and this second step goes through only because step 3 rules out any third class of decays.

```lean
/-- Fraction of neutron decays whose final state contains a proton. -/
def World.protonBranching (w : World) : ℝ := w.protonRate / w.totalRate

/-- The proton-emitting branching fraction rounds to 99 percent. -/
def Result (w : World) : Prop :=
  197 / 200 < w.protonBranching ∧ w.protonBranching ≤ 199 / 200
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says more than Result does, and one part of it is wrong.
  - **Rounding claim is wrong at the edge.** Result allows a proton fraction in (197/200, 199/200], which is (98.5%, 99.5%]. The upper endpoint 199/200 = 99.5% is allowed and comes from the dark fraction 1/200 that the Hypothesis permits. 99.5% rounds to 100% under round-half-up (and also under round-half-to-even). So "rounded to the nearest percent, it is exactly 99 percent" fails at the boundary. The two rounding conventions don't match: the Hypothesis counts 0.5% as "1%", but the Result doesn't count 99.5% as "99%".
  - **The converse isn't in Result.** The English also claims the converse (§ "The converse also holds", step 8). Result is only the bounds on the proton branching fraction.
- **FROM_WILD:** The content is protonBranching = 1 − darkBranching, with the hypothesis interval mirrored. That identity comes entirely from the modelling assumptions:
  - `light_baryon`, `baryon_cons`, `energy_cons` and `mass_nonneg` force every channel with nonzero rate to be either proton-emitting or a `DarkDecay`.
  - `DarkDecay` is defined to exclude the proton, so the two classes can't overlap.

  The wild claim (a dark branching of about 1%) only supplies a numerical interval, which gets subtracted from 1. The "no third channel" fact the English highlights is built from the structure axioms; it doesn't depend on dark decays existing. So this is a restatement of the hypothesis, not a consequence of it.
- **NOVELTY:** This is the starting point of the Fornal–Grinstein proposal itself: Br(n→p+anything) ≈ 99%, with about 1% going to dark channels, to explain the beam/bottle lifetime gap. The 2023 review covers the same picture and the constraints on it.
- **Verdict:** Not worth keeping. It's a tautological complement of the hypothesis, the English overstates it, and it's already in the source paper.

Search: "Fornal Grinstein neutron dark decay branching fraction 1% beam bottle Br(n→p+anything) 99%"

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein)](https://arxiv.org/pdf/1801.01124.pdf)
- [arXiv:2306.11349 (Fornal review)](https://web3.arxiv.org/pdf/2306.11349)
- [arXiv:1811.03086 (Dark Side of the Neutron?)](https://arxiv.org/pdf/1811.03086)
- [arXiv:1810.00862](https://arxiv.org/pdf/1810.00862)
- [arXiv:1802.01595 (Tang et al.)](https://arxiv.org/pdf/1802.01595)
