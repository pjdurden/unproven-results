# A one-percent dark branching forces a new light neutral particle to be produced in neutron decay

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-a-new-light-neutral-part-try1.lean](073-a-one-percent-dark-branching-forces-a-new-light-neutral-part-try1.lean)

## Result
In any world where about one percent of neutron decays are dark, there is a decay channel with nonzero rate that emits no proton, and one of its products is a new species. This species is not the proton, the electron or the antineutrino. It is electrically neutral and lighter than the neutron (mass below 939.565 MeV).

Put another way, the hypothesis is a statement about a ratio of total rates. From it you can read off a specific, producible particle: a neutral state below the neutron mass that is actually reached in a decay with no proton. A world can contain dark species, even light ones, and still fail this if those species never appear in a decay with nonzero rate.

## How it follows from the hypothesis
1. The hypothesis says the dark branching fraction is at least 1/200. If the dark rate were 0, the fraction would be 0/total = 0, which is less than 1/200. So the dark rate is not 0.
2. The dark rate is the infinite sum of the indicator-weighted rates. Every term is nonnegative, so the sum is at least 0. If every term were 0, the sum would also be at most 0, and so exactly 0, which step 1 rules out. So some final state s gives a nonzero indicator term.
3. A nonzero indicator term means s is a dark decay: s contains a dark species i and no proton. The term equals the rate of s, which is nonnegative and nonzero, so rate s > 0.
4. Write s = i :: t. Energy conservation applies to s because its rate is positive. It gives mass i + (sum of masses in t) < neutron mass. Every mass is nonnegative, so the sum over t is at least 0, and therefore mass i is below the neutron mass.
5. Dark species are neutral, so charge i = 0. The proton, electron and antineutrino are all visible and i is dark, so i is none of them.

## Why the hypothesis is needed
Take the sample world with dark branching 0. It still contains a dark fermion of mass 938 MeV, but only beta decay has positive rate, and beta decay emits a proton. So no proton-free channel with positive rate exists, and the Result fails. Having a light dark species in the spectrum is not enough. Only the claimed dark branching forces such a particle to actually be produced.

```lean
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    ∃ i ∈ s, i ≠ w.proton ∧ i ≠ w.electron ∧ i ≠ w.antineutrino ∧
      w.charge i = 0 ∧ w.mass i < neutronMass
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The English matches Result. Result says there is a decay channel with positive rate and no proton, and one of its products is a neutral species lighter than the neutron that is not the proton, electron or antineutrino. The English says the same thing and does not go further. It also notes, correctly, that having a light dark species in the spectrum does not by itself satisfy Result.

FROM_WILD fails because the hypothesis is only used to show darkRate ≠ 0. The "about one percent" part, the 1/200 to 3/200 window, never matters. Any nonzero dark branching gives the same Result, so the claim is really "a positive-rate dark decay exists ⇒ a dark product exists." The rest comes from model axioms that were built into World:
- `dark_neutral` gives charge 0.
- The `*_visible` fields give "not proton, electron or antineutrino."
- `energy_cons` plus `mass_nonneg` give "lighter than the neutron."
- `DarkDecay` (no proton, at least one dark product) is defined to be exactly that channel.

So Result just restates what darkRate > 0 means, using the axioms. It doesn't use the physics that makes the hypothesis wild, such as the lifetime gap or the size of the branching fraction. The counterexample with branching 0 only shows that some nonzero dark rate is needed, not that one percent is. The beam and bottle lifetimes are defined in the file but never used.

NOVELTY is KNOWN. Fornal and Grinstein state the kinematic requirement on the final state themselves: the dark final state has to be lighter than the neutron (and heavier than about 937.9 MeV). In the χγ channel the dark particle is neutral and sits just below m_n. The Result is a weaker form of that statement.

Search: "Fornal Grinstein neutron dark decay final state dark particle mass below neutron mass."

Sources:
- [arXiv 1801.01124 (PDF)](https://arxiv.org/pdf/1801.01124.pdf)
- [arXiv 1801.01124v2](https://arxiv.org/pdf/1801.01124v2)
- [ar5iv 1801.01124](https://ar5iv.arxiv.org/html/1801.01124)
- [ar5iv 1810.00862](https://ar5iv.labs.arxiv.org/html/1810.00862)
- [arXiv 2203.02758](https://arxiv.org/pdf/2203.02758)
- [Physics World](https://physicsworld.com/a/neutron-anomaly-might-point-to-dark-matter/)
