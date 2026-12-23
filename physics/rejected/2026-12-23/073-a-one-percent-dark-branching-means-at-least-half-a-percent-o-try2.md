# A one percent dark branching means at least half a percent of neutron decays leave no visible baryon number

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-means-at-least-half-a-percent-o-try2.lean](073-a-one-percent-dark-branching-means-at-least-half-a-percent-o-try2.lean)

## Result
The visible baryon number of a final state is the sum of the baryon numbers of its products that are not dark. The Result says that at least 1/200 of the total neutron decay rate goes into final states whose visible baryon number is zero or negative. So at least one neutron decay in two hundred takes the neutron's unit of baryon number out of the observable world. Either the dark sector carries baryon number or baryon number is violated, and the hypothesis fixes how often this happens.

## How it follows from the hypothesis
1. The total rate is a sum of nonnegative rates, so it is at least 0. If it were 0, the dark branching would be 0, which contradicts `1/200 ≤ darkBranching`. So `totalRate > 0`.
2. Multiplying out the lower bound gives `totalRate / 200 ≤ darkRate`.
3. Mass bound: in any decay with positive rate, each product is lighter than the neutron. Write the final state as `i ::ₘ t`. Energy conservation gives `mass i + Σ mass(t) < m_n`, and every mass in `t` is nonnegative.
4. Take a dark decay with positive rate and any visible product in it with positive baryon number. By step 3 that product is lighter than the neutron, so `light_baryon` says it is the proton. A dark decay emits no proton, so this cannot happen. Every visible product therefore has baryon number at most 0, and dark products count as 0. The visible baryon number of the whole final state is at most 0.
5. Compare the two rates channel by channel. The dark-decay indicator is at most the lost-baryon indicator: where the rate is positive, step 4 puts the channel in both sets, and elsewhere the left side is 0. Both indicators are summable because they lie between 0 and the summable rate. So `hasSum_le` gives `darkRate ≤ lostBaryonRate`.
6. Steps 2 and 5 together give `totalRate / 200 ≤ lostBaryonRate`.

## Why the hypothesis is needed
In the sample world with no dark branching (b = 0), ordinary beta decay is the only channel with positive rate. Its visible baryon number is exactly 1, so the lost-baryon rate is 0 while the total rate is 1, and the Result fails. More generally, in the sample worlds the lost-baryon rate equals the dark branching b. The 1/200 bound is the hypothesis's lower bound carried through the baryon-number argument: any smaller branching breaks it, and a merely positive branching does not give it.

```lean
open Classical in
/-- Visible baryon number of a final state: the summed baryon number of its non-dark products. -/
def World.visBaryon (w : World) (s : Multiset (Fin w.n)) : ℤ :=
  (s.map (fun i => if w.dark i then 0 else w.baryon i)).sum

/-- Total rate of neutron decays whose visible final state carries no positive baryon number. -/
def World.lostBaryonRate (w : World) : ℝ :=
  ∑' s, Set.indicator {s | w.visBaryon s ≤ 0} w.rate s

/-- At least half a percent of all neutron decays remove baryon number from the visible world. -/
def Result (w : World) : Prop := w.totalRate / 200 ≤ w.lostBaryonRate
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The Result only says that at least 1/200 of the total rate goes to channels whose visible baryon number is ≤ 0. The English adds things the Result does not say: "Either the dark sector carries baryon number or baryon number is violated," and "takes the neutron's unit of baryon number out of the observable world." Neither is formalised; nothing in Result mentions dark baryon number or violation. "Leave no visible baryon number" is also a bit loose for "≤ 0". The core inequality is right, but the claim says more than Result does, so I answer NO.
- **FROM_WILD:** The Result comes from definitions and modelling assumptions. The only thing taken from the hypothesis is the number 1/200.
  - `DarkDecay` is defined to exclude the proton.
  - `light_baryon` says the proton is the only visible baryon lighter than the neutron.
  - Together with `energy_cons`, those two give darkRate ≤ lostBaryonRate in every World, whatever the hypothesis says.
  - The hypothesis's lower bound is then just carried across: darkRate ≥ totalRate/200.
  - So Result is the hypothesis relabelled through an inequality that comes from the model. The upper bound (3/200) is unused. Nothing wild about neutrons decaying into the dark is needed beyond "the dark rate is at least X." The physics point is just "no proton out, so no visible baryon out," which the model builds in.
- **NOVELTY:** Fornal–Grinstein build the proposal on exactly this: the dark final-state fermion χ carries B = 1, so dark decays move baryon number out of the visible sector. Missing visible baryons at the size of the branching ratio is the premise of the proposal, not a consequence of it. Searched: "Fornal Grinstein neutron dark decay dark particle baryon number". Sources: [arXiv:1801.01124](https://arxiv.org/pdf/1801.01124.pdf), [OSTI PRL record](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly), [arXiv:2005.04240](https://arxiv.org/pdf/2005.04240) (χ has B = 1), [arXiv:2203.02758](https://arxiv.org/pdf/2203.02758) (baryon number in dark conversion), [Neutron's Dark Secret review](https://ar5iv.arxiv.org/html/2007.13931), [arXiv:2306.07509](https://arxiv.org/pdf/2306.07509).
- **Verdict:** Not worth keeping. It restates the hypothesis's lower bound, and the step that does the work is true by definition.
