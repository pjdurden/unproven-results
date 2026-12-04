# Dark neutron decay requires a light fermion that is either dark or carries no baryon number

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [073-dark-neutron-decay-requires-a-light-fermion-that-is-either-d-try3.lean](073-dark-neutron-decay-requires-a-light-fermion-that-is-either-d-try3.lean)

## Result
Suppose about one percent of free-neutron decays are dark. Then some final state with nonzero rate has three properties:
- it contains no proton;
- it contains a fermion (a species with odd twice-spin) lighter than the neutron;
- that fermion either belongs to the dark sector or has baryon number at most zero.

So a fermion still has to come out of the decay even when no proton is emitted. Spin conservation says one must appear. Energy conservation makes it lighter than 939.565 MeV. Because it is not the proton, it is either a dark fermion below the neutron mass or a visible non-baryonic fermion such as a lepton. Without dark decays this can fail: in a world with only ordinary beta decay, every decay mode emits a proton.

## How it follows from the hypothesis
1. The hypothesis gives a dark branching fraction of at least 1/200, so the dark rate is positive. If every dark final state had zero rate, every term of the dark-rate sum would vanish. The dark rate would then be 0, and so would the branching fraction, which contradicts 1/200 ≤ B. So some final state `s` has positive rate and is a dark decay. In particular, `s` contains no proton (`exists_dark`).
2. Spin conservation says the sum of twice-spins over `s` is odd. If every member of `s` had even twice-spin, the sum would be even (`even_sum_all`, by induction on the multiset). So some `i ∈ s` is a fermion.
3. All masses are nonnegative, so writing `s = i ::ₘ t` gives `mass i ≤ Σ mass` (`sum_map_nonneg`). Energy conservation then gives `mass i < neutronMass`.
4. Suppose `i` is not dark and has positive baryon number. It is visible, baryonic and lighter than the neutron, so `light_baryon` forces `i = proton`. But `s` contains no proton, which is a contradiction. So `i` is dark or has baryon number ≤ 0.

## Why the hypothesis is needed
In the sample world with dark branching 0, the only decay with nonzero rate is ordinary beta decay `{p, e, ν̄}`. That decay contains the proton, so no final state without a proton has nonzero rate, and the Result fails (`needs`). Only the dark branching hypothesis forces a decay mode without a proton to exist. Spin, energy and baryon conservation then determine what that mode must contain.

```lean
/-- Some proton-free decay channel with nonzero rate emits a fermion lighter than the
neutron that is either a dark-sector particle or carries no positive baryon number. -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    ∃ i ∈ s, Odd (w.twoSpin i) ∧ w.mass i < neutronMass ∧ (w.dark i ∨ w.baryon i ≤ 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English body states the same three things Result does: a decay with positive rate, no proton in it, and a fermion lighter than the neutron that is dark or has baryon number ≤ 0. One small problem is the title, which says "carries no baryon number" when the formal condition is ≤ 0. The body says "at most zero", so I count this as a match.

**FROM_WILD.** The answer is NO for three reasons:
- **Only "the dark rate is above zero" is used.** The proof takes one thing from the hypothesis: some dark final state has positive rate. The ~1% value (1/200 ≤ B < 3/200) plays no part. Any B > 0 gives the same result, and so would any decay without a proton. The "wild" magnitude is decorative.
- **The rest comes from axioms the authors wrote into the model.** Spin conservation (`spin_cons`) forces a fermion into the final state. Energy conservation and nonnegative masses (`energy_cons`, `mass_nonneg`) make every product lighter than the neutron. The "dark or baryon ≤ 0" condition is just the rule that the proton is the only light visible baryon (`light_baryon`), restated. In substance, Result says: if a neutron decays without a proton, angular momentum conservation means some lighter fermion that isn't a proton comes out. That is textbook physics, not a consequence of the dark-decay idea.
- **The "why the hypothesis is needed" argument is weak.** It shows only that a world with nothing but beta decay has no proton-free channel. That is the trivial case.

**NOVELTY.** The result is known, and in a much stronger form. Fornal and Grinstein (arXiv:1801.01124, PRL 120, 191801) require exactly this: a dark fermion χ in the final state. Their channels are n → χγ, n → χe⁺e⁻ and n → χφ. They require the final state's total mass to lie between m_p − m_e and m_n. They also give a narrow mass window for χ, about 937.9 MeV up to about m_p + m_e ≈ 938.78 MeV. The lower end comes from ⁹Be stability and the upper end from χ itself being stable. The Lean Result recovers only the loose bound m_χ < m_n and is weaker than the source paper. Follow-up papers repeat the window, for example on neutron stars (arXiv:1802.08282, arXiv:2203.02758). My search was one standard query; I did not open the full papers.

**Verdict:** don't keep it. The theorem is a weaker version of a known statement and rests on built-in conservation laws, not on the wild hypothesis.

Sources:
- [Fornal & Grinstein, arXiv:1801.01124](https://arxiv.org/pdf/1801.01124.pdf)
- [ar5iv version of 1801.01124](https://ar5iv.arxiv.org/html/1801.01124)
- [Testing dark decays of baryons in neutron stars, arXiv:1802.08282](https://arxiv.org/pdf/1802.08282)
- [Consequences of neutron decay inside neutron stars, arXiv:2203.02758](https://arxiv.org/pdf/2203.02758)
- [Inside Science: dark matter and neutron death](https://www.aip.org/inside-science/what-can-the-death-of-a-neutron-tell-us-about-dark-matter)
