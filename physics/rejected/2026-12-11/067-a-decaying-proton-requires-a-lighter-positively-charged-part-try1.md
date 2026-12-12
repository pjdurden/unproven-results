# A decaying proton requires a lighter positively charged particle

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [067-a-decaying-proton-requires-a-lighter-positively-charged-part-try1.lean](067-a-decaying-proton-requires-a-lighter-positively-charged-part-try1.lean)

## Result
In any world where the hypothesis holds, some particle species has positive electric charge and a mass strictly below the proton mass of 938.272 MeV. So the proton cannot be the lightest positively charged particle. In the real world that lighter particle is the positron.

## How it follows from the hypothesis
1. The hypothesis gives an open decay channel `F` with `0 < rate proton F`. The proof uses only this part of it. The proof never uses the baryon-number clause or the survival limit.
2. Charge conservation for this channel says that the charges in `F` add up to the proton's charge, which is 1. That total is positive.
3. Lemma `exists_pos_of_sum_pos` (proved by induction on the multiset): if a sum over a multiset is positive, at least one term is positive. So some product `a ∈ F` has positive charge.
4. The decay is kinematically allowed, so the masses in `F` add up to less than 938.272.
5. Lemma `le_sum_of_mem` (proved by induction, using `sum_nonneg`): when all masses are nonnegative, any one member's mass is at most the total mass. So `mass a ≤ (sum of masses in F) < 938.272`.

## Why the hypothesis is needed
Take a world with a single species, the proton, and no decay channels. It meets every modelling assumption. Its only positively charged particle is the proton, and the proton is not lighter than itself, so the Result fails. That world is stable. The Result comes from the proton actually decaying while keeping its charge and obeying kinematics.

```lean
/-- Some species is positively charged and strictly lighter than the proton (938.272 MeV). -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, 0 < w.charge a ∧ w.mass a < 938.272
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Verdict: not worth keeping.

1. MATCH: The headline and the main sentence say the same thing as `Result`: some species has positive charge and mass below 938.272 MeV. "The proton cannot be the lightest positively charged particle" is an equivalent restatement. "In the real world that lighter particle is the positron" goes beyond `Result`, but it is side commentary, not part of the formal claim.

2. FROM_WILD: The wild part of the hypothesis is baryon-number violation, and the proof never uses it. The write-up admits this ("never uses the baryon-number clause or the survival limit"). The proof only needs a proton decay channel with positive rate. Given that, the result follows from two modelling assumptions, `charge_cons` and `kinematic`, plus nonnegative masses and two small multiset lemmas. The same argument works for any decaying particle with positive charge, including one decaying by a channel that conserves baryon number (the toy world allows that). So this is a generic fact: a decay that conserves charge and is kinematically allowed needs a lighter product with the same sign of charge. It is not a consequence of protons decaying via GUT baryon violation. The "why the hypothesis is needed" counterexample (a stable proton) only shows that some decay is needed, not that baryon violation is. The survival-limit clause is also redundant, since a positive rate already forces it.

3. NOVELTY: This is the textbook charge-conservation argument. It is the same reason the electron is stable: it is the lightest charged particle, so it has nothing to decay into. Proton decay modes are always written with a positron or another light positive lepton (p → e⁺π⁰, e⁺γ, μ⁺π⁰) for exactly this reason. Search: "proton decay requires lighter positively charged particle charge conservation positron kinematically allowed". Sources: https://en.wikipedia.org/wiki/Proton_decay ; https://profmattstrassler.com/?p=1333 (electron is the lightest charged particle, so it is stable; the proton needs a lighter charged partner) ; https://arxiv.org/pdf/0810.4551 (p → e⁺π⁰ and e⁺γ as baryon-violating modes).
