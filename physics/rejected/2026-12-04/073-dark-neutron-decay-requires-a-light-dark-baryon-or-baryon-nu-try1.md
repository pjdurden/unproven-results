# Dark neutron decay requires a light dark baryon or baryon-number violation

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [073-dark-neutron-decay-requires-a-light-dark-baryon-or-baryon-nu-try1.lean](073-dark-neutron-decay-requires-a-light-dark-baryon-or-baryon-nu-try1.lean)

## Result
In any world where about one percent of neutron decays are dark, some decay with nonzero rate has all of these properties:
- it emits no proton;
- it contains a dark particle lighter than the neutron (below 939.565 MeV);
- one of two things holds. Either a dark product of that decay is lighter than the neutron and carries positive baryon number (a "dark baryon"), or the final state's total baryon number is at most 0. In the second case baryon number is violated by at least one full unit.

So the hypothesis forces a choice. The dark sector must carry baryon number below the neutron mass, or neutron decay must break baryon number outright. The only visible light baryon, the proton, cannot help because a dark decay emits no proton.

## How it follows from the hypothesis
1. (`dark_channel`) The hypothesis gives `darkBranching ≥ 1/200`. Suppose no dark final state had a positive rate. Rates are nonnegative, so every dark rate would be zero. Then `darkRate = 0` and `darkBranching = 0 / totalRate = 0 < 1/200`, a contradiction. So some final state `s` with `0 < rate s` contains a dark particle and no proton.
2. (`mem_mass_lt`) Energy conservation says the masses in `s` sum to less than the neutron mass. All masses are nonnegative, so each product in `s` is lighter than the neutron. In particular the dark product found in step 1 is.
3. Assume no dark product of `s` is a light particle with positive baryon number. Take any product `j` of `s` and suppose `baryon j > 0`. If `j` is dark, this contradicts the assumption, because `j` is light by step 2. If `j` is visible, the axiom `light_baryon` says a visible baryon lighter than the neutron is the proton. But `s` contains no proton. So every product has `baryon ≤ 0`.
4. (`sum_map_nonpos`) A sum of nonpositive integers is nonpositive, so the total baryon number of `s` is at most 0.

## Why the hypothesis is needed
Take the sample world with dark branching 0. The only decay with nonzero rate is ordinary beta decay `{p, e, ν̄}`, which contains a proton. So no decay without a proton ever happens, and the Result fails (`needs`).

```lean
/-- Some neutron decay that actually happens emits no proton, contains a dark particle
lighter than the neutron, and either a light dark product carries positive baryon number
or the final state's baryon number is at most zero (baryon number violated). -/
def Result (w : World) : Prop :=
  ∃ s : Multiset (Fin w.n), 0 < w.rate s ∧ w.proton ∉ s ∧
    (∃ i ∈ s, w.dark i ∧ w.mass i < neutronMass) ∧
    ((∃ i ∈ s, w.dark i ∧ 0 < w.baryon i ∧ w.mass i < neutronMass) ∨
      (s.map w.baryon).sum ≤ 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes Result correctly. Result says some final state has positive rate, contains no proton, contains a dark particle lighter than the neutron, and either has a light dark product with positive baryon number or has total baryon number ≤ 0. Baryon numbers are integers and the neutron's is 1, so "violated by at least one full unit" is right. The remark that the proton cannot help is commentary, not an added claim.
- **FROM_WILD.** The "about one percent" part of the hypothesis does no work.
  - The proof uses only `darkBranching ≥ 1/200`, and only to get darkRate > 0, which means some dark channel exists. Any nonzero dark branching ratio would give the same result. The upper bound 3/200 is never used, nor is the beam/bottle lifetime gap.
  - Once a dark channel exists, the rest is bookkeeping from axioms built into the model. `energy_cons` with `mass_nonneg` makes every product lighter than the neutron. `light_baryon` says the only light visible baryon is the proton. `DarkDecay` excludes the proton by definition.
  - So the theorem amounts to "if a dark decay exists, then baryon number goes to a light dark state or is violated." That is the modelling assumptions restated, not a consequence of the claim being tested. `baryon_cons` isn't even needed.
  - The `needs` counterexample only shows that a dark channel is required, not that one percent is.
- **NOVELTY.** This is the starting point of Fornal and Grinstein (2018). Their model introduces a dark fermion χ carrying baryon number 1, between about 937.9 and 939.565 MeV. That mass is needed to keep baryon number conserved and to keep ⁹Be and the proton stable. The 937.900 and 938.783 MeV bounds I searched for didn't show up in the results, so I haven't checked those exact numbers. Later papers on neutron decays to "dark baryons" in neutron stars use the same premise.
- **Verdict:** not worth keeping. The result is trivial given the model, the hypothesis is used only as a decoration, and the content is already in the literature.
- **Searches:** "Fornal Grinstein dark matter interpretation neutron decay anomaly baryon number dark particle mass".

Sources:
- [arXiv 1801.01124 (Fornal & Grinstein)](https://arxiv.org/abs/1801.01124v2)
- [PRL 120, 191801](https://link.aps.org/doi/10.1103/PhysRevLett.120.191801)
- [OSTI record](https://www.osti.gov/pages/biblio/1436537-dark-matter-interpretation-neutron-decay-anomaly)
- [Neutron decays to dark baryons in neutron star matter, arXiv 2509.25838](https://arxiv.org/pdf/2509.25838)
