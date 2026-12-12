# A one-percent dark branching forces a decay channel that loses visible baryon number to a dark product lighter than the neutron

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-a-decay-channel-that-los-try1.lean](073-a-one-percent-dark-branching-forces-a-decay-channel-that-los-try1.lean)

## Result
Assume about one percent of free-neutron decays are dark. Then the neutron has a decay channel with nonzero rate that has three properties:
1. It emits no proton.
2. It contains a dark particle whose mass is below the neutron mass (939.565 MeV).
3. None of its visible products carries positive baryon number.

So the visible sector loses at least one unit of baryon number in this channel. If baryon number is conserved overall, the dark sector must carry it, and some dark state must sit below the neutron mass.

## How it follows from the hypothesis
1. The total rate is a sum of nonnegative rates, so it is nonnegative. If it were zero, the dark branching fraction would be zero, which contradicts the lower bound of 1/200. So the total rate is positive. The dark rate equals the branching fraction times the total rate, so it is positive too.
2. The dark rate is a sum of nonnegative indicator terms. If no dark channel had positive rate, every term would be zero and so would the sum. So some channel `s` is a dark decay with `rate s > 0`: it contains a dark particle `i` and no proton.
3. Energy conservation says the masses in `s` add up to less than the neutron mass. All masses are nonnegative, so each single product, `i` included, is lighter than the neutron.
4. Take any visible product `j` of `s` and suppose its baryon number were positive. By step 3 it is lighter than the neutron. The axiom that the proton is the only visible baryon lighter than the neutron then makes `j` the proton. But `s` contains no proton, so this is impossible. Every visible product therefore has baryon number at most zero.

## Why the hypothesis is needed
Take the sample world with dark branching 0. Only the ordinary beta channel {p, e, ν̄} has positive rate. That channel contains the proton, and it has no dark particle at all. So no channel with the required properties exists, and Result fails.

```lean
/-- There is a neutron decay mode with nonzero rate that emits no proton, contains a dark
particle lighter than the neutron, and whose visible products carry no positive baryon
number. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    (∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass) ∧
    (∀ j ∈ s, ¬ w.dark j → w.baryon j ≤ 0)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The three numbered properties in the English match `Result`, but the English claims more than `Result` does. The closing paragraph says that if baryon number is conserved overall, the dark sector must carry it. `Result` says nothing about where the baryon number goes. It only says each visible product has baryon number ≤ 0. The title and setup also lean on "about one percent", but only the lower bound 1/200 is ever used. So the English is more than `Result` states, and I am answering NO.
- **FROM_WILD:** The hypothesis does almost no work. All the proof takes from it is that the dark rate is above zero. Any nonzero dark branching would do, so "one percent" is decorative. Everything else comes from modelling axioms inside `World`: summing nonnegative terms, energy conservation with nonnegative masses, and `light_baryon`. `DarkDecay` already means "has a dark particle and no proton". So the argument is just "dark decays exist, so a dark decay channel exists", with two extra properties that follow straight from the axioms. That restates the hypothesis plus the model's assumptions; it is not a consequence of the wild claim. The sample world with branching 0 only shows that some dark decay is needed, not that the 1% matters.
- **NOVELTY:** This is the starting setup of the original paper. Fornal and Grinstein require the sum of final-state masses to be below the neutron mass (939.565 MeV) and say the dark channel breaks visible baryon number conservation, with the dark particle carrying it. The bound is commonly quoted as 937.9 MeV < m_χ < 939.565 MeV. Later papers narrow it to about 937.9–938.7 MeV. The neutron-star follow-ups build on the same point.
- **Searches:** one query: "Fornal Grinstein neutron dark decay dark particle mass 937.9 939.565 MeV baryon number".
- **Verdict:** Not worth keeping. The result is trivial and already known.

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein)](https://arxiv.org/abs/1801.01124)
- [ar5iv HTML of 1801.01124](https://ar5iv.arxiv.org/html/1801.01124)
- [Physics World: neutron anomaly might point to dark matter](https://physicsworld.com/a/neutron-anomaly-might-point-to-dark-matter/)
- [arXiv:1802.08282 – Testing dark decays of baryons in neutron stars](https://arxiv.org/pdf/1802.08282)
- [arXiv:1802.08427 – Neutron star properties and light dark matter](https://arxiv.org/pdf/1802.08427)
- [arXiv:2203.02758 – Consequences of neutron decay inside neutron stars](https://arxiv.org/pdf/2203.02758)
