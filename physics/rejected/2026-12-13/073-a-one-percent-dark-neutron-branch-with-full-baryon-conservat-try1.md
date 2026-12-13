# A one-percent dark neutron branch with full baryon conservation needs a dark baryon lighter than the neutron

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [073-a-one-percent-dark-neutron-branch-with-full-baryon-conservat-try1.lean](073-a-one-percent-dark-neutron-branch-with-full-baryon-conservat-try1.lean)

## Result
Take any world where the hypothesis holds and where baryon number is conserved in every neutron decay, dark decays included. Then some dark species has positive baryon number and a mass below the neutron's 939.565 MeV. So the dark sector must contain a dark baryon below the neutron mass. Fornal and Grinstein introduced such a particle in their model. Here it follows from the branching fraction together with the conservation laws and spectrum of `World`.

## How it follows from the hypothesis
1. **The total rate is positive.** Every rate is nonnegative, the rates are summable, and beta decay has positive rate. So `totalRate > 0`.
2. **The dark rate is positive.** The hypothesis gives `darkBranching ≥ 1/200 > 0`. Since `darkRate = darkBranching * totalRate`, it follows that `darkRate > 0`.
3. **Some dark channel has positive rate.** Suppose every final state satisfying `DarkDecay` had rate zero. Then every term in the indicator sum is zero, so `darkRate = 0`, which contradicts step 2. So some final state `s` has positive rate, contains a dark particle and contains no proton.
4. **Some product in that channel has positive baryon number.** By baryon conservation, the baryon numbers over `s` sum to 1. If an integer sum over a multiset is positive, at least one term is positive (proved by multiset induction). So some `i ∈ s` has `baryon i > 0`.
5. **That product is lighter than the neutron.** Masses are nonnegative, so `mass i` is at most the total mass of `s`. Energy conservation makes that total less than `neutronMass`.
6. **That product is dark.** If `i` were visible, `light_baryon` would force `i = proton`. But `s` contains no proton. So `i` is dark, has positive baryon number and is lighter than the neutron.

## Why the hypothesis is needed
Take the sample world with zero dark branching. Its only decay is ordinary beta decay, which conserves baryon number, so the premise of Result holds. Its only dark species, index 3, has baryon number 0. So no dark species has positive baryon number, and Result fails. In this world the dark sector is present but carries no baryon number. The conclusion therefore comes from the dark branch that the hypothesis forces to exist, not from having dark species at all.

```lean
/-- If baryon number is conserved in every neutron decay, some dark species
carries positive baryon number and is lighter than the neutron. -/
def Result (w : World) : Prop :=
  (∀ s, 0 < w.rate s → (s.map w.baryon).sum = 1) →
    ∃ i, w.dark i ∧ 0 < w.baryon i ∧ w.mass i < neutronMass
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches Result, given the Hypothesis → Result framing. "Dark baryon" means a dark species with `baryon > 0`, and "lighter than the neutron" means `mass < neutronMass`. One small overstatement: the title says "one-percent", but the proof only uses `darkBranching > 0`. The size of the branch plays no part.
- **From wild: no.** The hypothesis does only one thing: it guarantees some `DarkDecay` channel has a positive rate. The 1/200–3/200 window could be any positive number. After that, the result follows almost directly from the modelling assumptions:
  - `DarkDecay` is defined to exclude the proton.
  - `light_baryon` says the only visible baryon lighter than the neutron is the proton.
  - Energy conservation and nonnegative masses bound each product's mass.
  - The extra premise of full baryon conservation supplies a product with positive baryon number.
  
  The conclusion is then forced by how `World` and `DarkDecay` were built: a channel with no proton but baryon number 1 must contain a light baryon that is not the proton, so it must be dark. The physics content of the hypothesis (the 1% figure, the lifetime gap) is never used. Its only role is "a dark decay exists", which is a trivial use. The `notAlways` counterexample only shows the dark channel has to exist. It doesn't show that anything about the wild claim matters.
- **Novelty: known.** This is the starting point of Fornal & Grinstein (arXiv:1801.01124). Their dark particle χ carries baryon number 1, and they state its mass window as 937.900 MeV < m_χ < 938.783 MeV. The lower bound comes from nuclear stability and the upper bound from the neutron mass. I fetched the abstract page, which only mentions "a dark decay channel… involving one or more dark sector particles". The mass window and baryon-number assignment are from my knowledge of the paper's body and I did not check them against the full text. Follow-up work treats it as standard that a baryon-number-carrying dark fermion below the neutron mass is needed, for example the neutron-star constraints in Baym et al., McKeen et al. and Motta et al., all 2018.
- **Verdict:** not worth keeping. The result is built into the definitions, and the qualitative claim is already in the source paper.

Sources:
- https://arxiv.org/abs/1801.01124
- https://arxiv.org/abs/2306.11349
