# A one percent dark branching forces a proton-free decay channel that has a dark particle lighter than the neutron and carries no visible baryon number

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branching-forces-a-proton-free-decay-chan-try1.lean](073-a-one-percent-dark-branching-forces-a-proton-free-decay-chan-try1.lean)

## Result
In every world where the hypothesis holds, the free neutron has a decay channel with nonzero rate that:
1. contains a dark-sector particle whose mass is below the neutron mass of 939.565 MeV, and
2. has no visible product with positive baryon number.

In that channel at least one unit of baryon number leaves the visible world. Seen only from the visible sector, baryon number looks violated.

## How it follows from the hypothesis
1. **A dark channel exists.** Suppose no final state is both a dark decay and has positive rate. Every rate is nonnegative, so the dark indicator function is zero everywhere. Then `darkRate` is a sum of zeros, which is 0, and `darkBranching = 0 / totalRate = 0`. That contradicts the lower bound of 1/200 in the hypothesis. So some final state `s` has positive rate, contains a dark species `i`, and contains no proton.
2. **Each mass is at most the total.** All masses are nonnegative. A multiset induction shows that the mass of any member of `s` is at most the total mass of `s`.
3. **The dark particle is lighter than the neutron.** Energy conservation says the total mass of `s` is less than `neutronMass`. With step 2, `mass i < neutronMass`.
4. **No visible baryon survives.** Take any visible product `j` of `s` and suppose its baryon number is positive. The same argument as in step 3 gives `mass j < neutronMass`. Then `light_baryon` forces `j = proton`. But step 1 says the proton is not in `s`, which is a contradiction. So every visible product has baryon number at most 0.

## Why the hypothesis is needed
Take the sample world with dark branching 0. Its only channel with positive rate is ordinary beta decay, n → p e ν̄. That channel contains the proton, which is visible and has baryon number 1. So no channel satisfies the Result, and `needs` proves exactly this. The conservation laws alone never produce a proton-free channel. The positive dark fraction is what produces one.

```lean
/-- Some neutron decay channel with nonzero rate contains a dark particle lighter than the
neutron, and none of its visible products carries positive baryon number. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧
    (∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass) ∧
    ∀ j ∈ s, ¬ w.dark j → w.baryon j ≤ 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English matches Result with only minor overstatement.
  - "Proton-free" is implied by the third clause. The proton is visible and has baryon number 1, so "no visible product with positive baryon" rules it out.
  - "At least one unit of baryon number leaves the visible world" is a gloss Result does not state. It is defensible, though: the visible baryon sum in the channel is ≤ 0, while the neutron carries 1.
  - The title says a *one percent* branching "forces" the channel. In fact any branching above zero does. That is weaker use of the hypothesis, not a mismatch.
- **FROM_WILD: NO.** The hypothesis matters only through darkRate > 0, i.e. some channel that is dark, has positive rate and contains no proton. Everything after that comes from the modelling assumptions, not from the wild claim:
  - "Dark particle lighter than the neutron" follows from `energy_cons` plus nonnegative masses.
  - "No visible baryon" follows from the definition `DarkDecay ⇒ proton ∉ s` plus the axiom `light_baryon`.
  - So Result is just the definition of DarkDecay unpacked through the World axioms. The 1/200 lower bound is used only as "≠ 0" and the 3/200 upper bound is never used. A hostile referee would call this a near-restatement of "a dark decay channel exists". The `needs` counterexample (branching 0) only shows that the hypothesis is not vacuous, not that the result is deep.
- **NOVELTY: KNOWN.** Fornal & Grinstein (PRL 120, 191801) already require the dark final state's total mass to sit below m_n: (m_p − m_e) < M_f < m_n, with dark fermion masses roughly 937.9–938.7 MeV. They list proton-free channels n → χγ, χe⁺e⁻, χφ, and say the dark particle must carry baryon number so that baryon number is conserved. The Lean Result is a weaker, purely kinematic version of this. Search: "Fornal Grinstein neutron dark decay dark particle mass below neutron mass baryon number".
- **Verdict:** not worth keeping. It is a tautological unpacking of the hypothesis and is already in the source paper in a stronger form.

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein)](https://arxiv.org/abs/1801.01124)
- [ar5iv HTML of 1801.01124](https://ar5iv.arxiv.org/html/1801.01124)
- [OSTI record, PRL version](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [arXiv:1802.08282 (neutron-star tests)](https://arxiv.org/pdf/1802.08282)
