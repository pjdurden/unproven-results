# A one-percent dark branch means visible baryon number disappears in at least half a percent of neutron decays

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branch-means-visible-baryon-number-disapp-try3.lean](073-a-one-percent-dark-branch-means-visible-baryon-number-disapp-try3.lean)

## Result
Define the **visible baryon number** of a final state as the sum of the baryon numbers of its Standard Model (non-dark) products. A neutron starts with baryon number 1. The **baryon-loss rate** is the total rate of channels whose visible baryon number is 0 or less, meaning a whole unit of baryon number has left the visible world.

Result: the total neutron decay rate is at most 200 times the baryon-loss rate. So at least 1 in 200 neutron decays carries the neutron's baryon number out of the Standard Model sector. If total baryon number is conserved, the dark products must carry it, so the dark sector has to contain baryon-number-carrying matter.

The model only imposes baryon conservation on purely visible decays, and it says nothing about dark baryon number. The violation is forced by kinematics: energy conservation, nonnegative masses, and the proton being the only visible baryon lighter than the neutron.

## How it follows from the hypothesis
1. Any single channel's rate is at most the total rate (`rate_le_total`). Ordinary beta decay has positive rate, so the total rate is positive.
2. The hypothesis says the dark branching fraction is at least 1/200. Because the total rate is positive, this means the total rate is at most 200 times the dark rate.
3. Take a dark decay channel with positive rate (`visibleBaryon_nonpos`). Suppose some visible product had positive baryon number. All masses are nonnegative, so that product weighs no more than the whole final state (`mass_le_of_mem`). By energy conservation the final state is lighter than the neutron. Then `light_baryon` says the product is the proton, but a dark decay contains no proton. So every visible product has baryon number 0 or less, and the visible baryon number is 0 or less.
4. So channel by channel, the dark-decay part of the rate is at most the baryon-loss part (`dark_le_loss`). Both are summable (`summ_ind`), so summing gives dark rate ≤ baryon-loss rate.
5. Putting steps 2 and 4 together: total rate ≤ 200 × dark rate ≤ 200 × baryon-loss rate.

## Why the hypothesis is needed
Take the sample world with dark branching 0. The only channel with nonzero rate is n → p e⁻ ν̄. It is fully visible, so `baryon_cons` gives it visible baryon number exactly 1. Every channel that loses visible baryon number therefore has rate 0, so the baryon-loss rate is 0 while the total rate is 1, and Result fails. All the world's other axioms hold, so only the nonzero dark branch can force baryon number out of the visible sector.

```lean
open Classical in
/-- Baryon number carried by the visible (Standard Model) products of a final state. -/
def visibleBaryon (w : World) (s : Multiset (Fin w.n)) : ℤ :=
  (s.map (fun i => if w.dark i then 0 else w.baryon i)).sum

/-- Total rate of neutron decays in which the visible sector loses the neutron's
baryon number (visible baryon number at most zero). -/
def baryonLossRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | visibleBaryon w s ≤ 0} w.rate s

/-- At least one neutron decay in 200 removes a unit of baryon number from the
visible world. -/
def Result (w : World) : Prop :=
  w.totalRate ≤ 200 * baryonLossRate w
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The Lean `Result` says only `totalRate ≤ 200 * baryonLossRate`, where the baryon-loss rate counts channels whose visible baryon number is ≤ 0. The headline ("visible baryon number disappears in at least half a percent of neutron decays") fits that. The English goes further in three places:
- "a whole unit of baryon number has left the visible world" is only true when visible B = 0 exactly. The Lean condition also allows negative visible B, which can mean more than one unit is lost.
- "the dark sector has to contain baryon-number-carrying matter" is not in `Result`. The model gives dark species a `baryon` field but never ties it to any conservation law, so this is commentary the theorem doesn't support.
- "One-percent dark branch" is a loose description. Only the lower bound 1/200 is used, and the "≈1%" part of the hypothesis does no work.

So the English says more than `Result`, and the answer is NO.

**FROM_WILD.** The step that matters is: a dark decay with positive rate has visible baryon number ≤ 0. That comes entirely from modelling choices:
- `DarkDecay` is defined to exclude the proton.
- `light_baryon` says the proton is the only visible baryon lighter than the neutron.
- `energy_cons` and `mass_nonneg` finish the argument.

The hypothesis only supplies the number 1/200. The theorem amounts to "dark rate ≥ total/200, and dark rate ≤ loss rate by definition and kinematics." That is a definitional unpacking plus a monotone tsum bound, a near-restatement of the hypothesis with the wild content used only as a numeric lower bound. The "why the hypothesis is needed" counterexample is weak too: it only shows that some lower bound on non-proton decays is needed, not that the dark-matter claim is.

**NOVELTY.** This is the founding premise of the scenario, not a consequence of it. Fornal and Grinstein explicitly give the dark final-state particle χ baryon number 1, so that n → χγ and similar channels carry the neutron's baryon number out of the visible sector. Strumia's variant uses three χ's with B = 1/3 each. That "n → dark without a proton" means visible baryon number is lost is textbook within this literature. It also follows from Br(n → p + anything) ≈ 99%, which the paper states directly.

Searches: "Fornal Grinstein neutron dark decay dark particle baryon number …" (standard).
Sources:
- [arXiv:1801.01124 (Fornal & Grinstein)](https://arxiv.org/abs/1801.01124) / [ar5iv version](https://ar5iv.arxiv.org/html/1801.01124)
- [OSTI record, PRL 120, 191801](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [Fornal, BLV2020 slides (χ carries baryon number)](https://indico.fnal.gov/event/44269/contributions/190577/attachments/130908/159882/B_Fornal_BLV2020.pdf)
- [arXiv:2203.02758 (neutron decay in neutron stars)](https://arxiv.org/pdf/2203.02758)

**Verdict:** don't keep it.
