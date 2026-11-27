# A one percent dark branch drains visible baryon number one way, and forces a dark baryon lighter than the neutron if baryon number is conserved

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [073-a-one-percent-dark-branch-drains-visible-baryon-number-one-w-try1.lean](073-a-one-percent-dark-branch-drains-visible-baryon-number-one-w-try1.lean)

## Result

Split the baryon number of each neutron final state into a visible part and a dark part. Then:

1. At least 0.5 percent of all neutron decays, by rate, leave visible baryon number at most zero. The visible world loses the whole unit of baryon number the neutron carried.
2. Suppose baryon number is conserved in every neutron decay, dark decays included. Then:
   - no allowed decay gives the dark sector negative baryon number;
   - at least 0.5 percent of decays give it one or more units;
   - there is a dark species with positive baryon number and mass below 939.565 MeV.

So the hypothesis leaves two options. Either baryon number is violated in neutron decay, or ordinary matter is pumped into a dark baryon lighter than the neutron. This transfer never runs toward dark antimatter. The frozen statement assumes neither that dark particles carry baryon number nor that baryon number is conserved in dark decays.

## How it follows from the hypothesis

1. The branching bound makes the total rate positive and the dark rate at least 1/200 of it (`dark_bound`).
2. Masses are nonnegative, so energy conservation makes every product of an allowed decay lighter than the neutron (`mem_light`).
3. The only visible baryon below the neutron mass is the proton, so every other visible product has baryon number at most zero (`light_nonpos`). A dark decay has no proton, so its visible baryon number is at most zero (`visB_nonpos`).
4. Two protons exceed the neutron mass, so an allowed decay has at most one. Hence visible baryon number is at most one in every allowed decay (`visB_le_one`).
5. Dark decays therefore lie in the set of visible-loss decays. Comparing the sums of rates gives part 1 (`rate_ge`).
6. Visible plus dark baryon number equals total baryon number (`visB_add_darkB`). Under conservation, step 4 makes the dark share nonnegative always, and step 3 makes it at least one in dark decays.
7. The dark rate is positive, so some dark decay occurs (`exists_dark`). Its dark share is at least one, so one of its dark products has positive baryon number, and step 2 bounds that product's mass.

## Why the hypothesis is needed

In the sample world with zero dark branching, only beta decay occurs and baryon number is conserved. The dark species there has baryon number zero, so the dark baryon required by part 2 does not exist. Energy, charge, spin and visible baryon conservation all hold in that world, so they do not give the result without the dark branch.

```lean
open Classical in
/-- Baryon number of a species if visible, zero if dark. -/
def World.visOne (w : World) (i : Fin w.n) : ℤ :=
  if w.dark i then 0 else w.baryon i

open Classical in
/-- Baryon number of a species if dark, zero if visible. -/
def World.darkOne (w : World) (i : Fin w.n) : ℤ :=
  if w.dark i then w.baryon i else 0

/-- Visible baryon number of a final state. -/
def World.visB (w : World) (s : Multiset (Fin w.n)) : ℤ := (s.map w.visOne).sum

/-- Dark baryon number of a final state. -/
def World.darkB (w : World) (s : Multiset (Fin w.n)) : ℤ := (s.map w.darkOne).sum

/-- Baryon number is conserved in every decay of the neutron, dark ones included. -/
def World.BaryonConserved (w : World) : Prop :=
  ∀ s, 0 < w.rate s → (s.map w.baryon).sum = 1

/-- At least 0.5 percent of decays leave no net visible baryon number; and if total baryon
number is conserved, the dark sector never receives negative baryon number, receives at least
one unit in at least 0.5 percent of decays, and contains a baryon lighter than the neutron. -/
def Result (w : World) : Prop :=
  w.totalRate / 200 ≤ ∑' s, Set.indicator {s | w.visB s ≤ 0} w.rate s ∧
  (w.BaryonConserved →
    (∀ s, 0 < w.rate s → 0 ≤ w.darkB s) ∧
    w.totalRate / 200 ≤ ∑' s, Set.indicator {s | 1 ≤ w.darkB s} w.rate s ∧
    ∃ i, w.dark i ∧ 0 < w.baryon i ∧ w.mass i < neutronMass)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH.** The numbered claims correspond to the Lean conjuncts:
- visB ≤ 0 in at least 1/200 of the total rate.
- Under BaryonConserved: darkB ≥ 0 in every allowed decay, darkB ≥ 1 in at least 1/200 of the total rate, and a dark species with baryon > 0 and mass < neutronMass.

Three wording quibbles, none decisive:
- The headline "one way" is proved in Result only under baryon conservation, and it concerns net dark baryon number per final state. An individual dark antibaryon inside a final state is not excluded.
- "A one percent dark branch" is really "at least 0.5 percent". The upper bound 3/200 is never used.
- The "Why the hypothesis is needed" counterexample is not part of Result. I did not count it as a claimed result.

**FROM_WILD.** The hypothesis is used, and Result can fail at zero dark branching. But its use is trivial.
- DarkDecay is defined as "a dark product and no proton". The modelling field `light_baryon` says the proton is the only visible baryon below the neutron mass. Together with energy conservation, "no proton" already means "no net visible baryon number". So part 1 is the hypothesis "dark rate ≥ 1/200 of total" pushed through a set inclusion, {DarkDecay} ⊆ {visB ≤ 0}, for the relevant decays. It is close to a restatement.
- Part 2, first clause (darkB ≥ 0) does not use the hypothesis at all. It follows from energy conservation (at most one proton), `light_baryon` and the added BaryonConserved assumption.
- Part 2, second clause is part 1 rewritten with darkB = 1 − visB. The 1/200 is carried through unchanged.
- Part 2, third clause needs only that some dark decay has positive rate. The value of one percent is irrelevant, and any ε > 0 gives the same clause. The mass bound is just energy conservation.
- The conclusion that a dark baryon carries the missing unit comes from the added BaryonConserved assumption, which is not in the hypothesis. Without it, only the near-restatement in part 1 remains.
- The beam/bottle lifetime definitions are not used.

**NOVELTY.** I found the physical content in the literature, not this exact Lean formulation. Evidence is from search summaries. My fetch of the 1801.01124 PDF returned unreadable binary, and the 2306.11349 abstract does not mention baryon number.
- https://arxiv.org/abs/1801.01124 : in the summary, a neutron decay final state of a photon and a Dirac fermion χ carrying unit baryon number. This is the conserving option in part 2.
- The search summary cites an unnamed review for the window 937.90 MeV < mχ < 939.57 MeV, i.e. a dark baryon lighter than the neutron, which is sharper than the claimed bound.
- https://arxiv.org/abs/2305.13377 : when dark fermions of O(1 GeV) mass carry baryon number, baryon violation is apparent rather than explicit. This is essentially the claimed "two options" and the visible-to-dark transfer.
- https://arxiv.org/abs/2306.11349 : review of neutron dark decay.
- https://arxiv.org/abs/2509.25838 : by title, neutron decays to dark baryons in neutron star matter.

The "never negative dark baryon number" clause and the rate-weighted inequality did not turn up verbatim, but they are immediate bookkeeping.

Searches:
1. "neutron dark decay baryon number conservation dark particle carries baryon number 1 mass lighter than neutron Fornal Grinstein or baryon number violation"
2. "neutron dark decay 'dark baryon' visible baryon number transferred to dark sector neutron lifetime anomaly 1% branching baryogenesis dark baryon mass 937.9 938.8 MeV"

**Verdict:** not worth keeping.

Sources:
- [arXiv 1801.01124](https://arxiv.org/abs/1801.01124)
- [arXiv 2305.13377](https://arxiv.org/pdf/2305.13377)
- [arXiv 2306.11349](https://arxiv.org/abs/2306.11349)
- [arXiv 2509.25838](https://arxiv.org/html/2509.25838v1)
