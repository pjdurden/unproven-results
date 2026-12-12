# Dark neutron decay forces a channel with no visible baryon, no net visible charge and a dark particle lighter than the neutron

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [073-dark-neutron-decay-forces-a-channel-with-no-visible-baryon-n-try3.lean](073-dark-neutron-decay-forces-a-channel-with-no-visible-baryon-n-try3.lean)

## Result

Suppose the neutron's dark branching fraction rounds to one percent. Then free-neutron decay has at least one final state with nonzero rate that has three properties:

1. It contains a dark particle whose mass is below the neutron mass, 939.565 MeV.
2. None of its visible products has positive baryon number. The visible products carry no baryons at all, so in the visible sector baryon number drops from 1 to at most 0.
3. Its visible products are electrically neutral overall.

The hypothesis is the only assumption. The other inputs are the kinematic rules built into the model: energy, charge and spin conservation, the masses of the proton and electron, and the fact that the proton is the only visible baryon lighter than the neutron. Without the hypothesis this can fail. In a world with only ordinary beta decay, every decay with nonzero rate emits a proton.

## How it follows from the hypothesis

1. The hypothesis gives a dark branching fraction of at least 1/200, so it is positive. The total dark rate is therefore nonzero, because a zero numerator would make the fraction zero.
2. The total dark rate is a sum, over final states, of the rate restricted to dark decays. If every term were zero the sum would be zero. So some final state s has a nonzero restricted rate. That s must be a dark decay: it contains a dark particle and no proton. Rates are nonnegative, so its rate is strictly positive.
3. Energy conservation applies to s: its total rest mass is below the neutron mass. All masses are nonnegative, so each particle in s weighs no more than the total (lemmas `map_mass_nonneg` and `mass_le_sum`). Every product of s, including the dark one, is therefore lighter than the neutron.
4. Suppose a visible product of s had positive baryon number. It is lighter than the neutron by step 3, so the light-baryon axiom says it is the proton. But s contains no proton. So every visible product has baryon number at most 0.
5. Charge conservation says the charges in s add up to zero. Dark particles are neutral, so the visible charges alone add up to zero.

## Why the hypothesis is needed

Take the sample world with dark branching 0. Its only decay with nonzero rate is p e⁻ ν̄. That decay contains no dark particle, and the dark channel's rate is zero. So no channel has the required form, and `needs` proves that Result fails there.

The hypothesis provides a dark channel with positive rate. The light-baryon axiom and the energy bound then strip that channel of any visible baryon, since nothing lighter than the neutron except the proton can carry one.

```lean
open Classical in
-- Some decay channel with nonzero rate contains a dark particle lighter than the neutron,
-- contains no visible product with positive baryon number, and has electrically neutral
-- visible products.
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧
    (∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass) ∧
    (∀ i ∈ s, ¬ w.dark i → w.baryon i ≤ 0) ∧
    (s.map (fun i => if w.dark i then (0 : ℤ) else w.charge i)).sum = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English claims more than Result says. Result only requires visible products to have baryon number ≤ 0. The English says "the visible products carry no baryons at all," which is stronger: a visible antibaryon (baryon number −1) is allowed by Result but ruled out by that sentence. The other two clauses (a dark particle lighter than 939.565 MeV, and zero net visible charge) match Result.

**FROM_WILD.** The hypothesis does almost no work. The proof uses it only to get darkRate > 0, which takes the lower bound 1/200 and ignores the upper bound 3/200. The "about one percent" claim, which is the wild part, plays no role: any positive dark branching fraction gives the same conclusion. Everything after that comes from the model itself:
- `DarkDecay` is defined so that there is a dark particle and no proton.
- `energy_cons` with `mass_nonneg` makes each product lighter than the neutron.
- `light_baryon` together with "no proton" forces visible baryon number ≤ 0.
- `charge_cons` with `dark_neutral` makes visible charge sum to zero.

So Result just unpacks the definition of a dark decay plus the built-in axioms. The "needs" counterexample (branching = 0) only shows that "some dark channel exists" is needed, which is trivial. Nothing about the lifetime gap or neutron stars is touched.

**NOVELTY.** This is exactly the starting point of Fornal–Grinstein. The dark final state must satisfy 937.900 MeV < M_f < 939.565 MeV, with candidate channels n → χγ and n → χφ. Their final states are baryon-free in the visible sector and electrically neutral by construction. Their bound is also sharper than Result's: the lower limit comes from ⁹Be stability, and m_χ < m_p + m_e keeps χ stable. Result is a weaker restatement of a known kinematic constraint. Not worth keeping.

Searches: "Fornal Grinstein neutron dark decay dark particle mass between 937.9 and 939.565 MeV final state".

Sources:
- [arXiv:1801.01124 ,  Dark Matter Interpretation of the Neutron Decay Anomaly](https://arxiv.org/abs/1801.01124)
- [ar5iv 1801.01124](https://ar5iv.arxiv.org/html/1801.01124)
- [arXiv:1811.03086 ,  Dark Side of the Neutron?](https://arxiv.org/pdf/1811.03086)
- [arXiv:2508.21754 ,  Neutron Dark Decay in Neutron Stars](https://arxiv.org/pdf/2508.21754)
