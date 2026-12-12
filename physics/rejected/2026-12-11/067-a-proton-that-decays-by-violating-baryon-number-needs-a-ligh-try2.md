# A proton that decays by violating baryon number needs a lighter particle whose baryon number differs from its charge

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [067-a-proton-that-decays-by-violating-baryon-number-needs-a-ligh-try2.lean](067-a-proton-that-decays-by-violating-baryon-number-needs-a-ligh-try2.lean)

## Result
A proton has baryon number equal to its electric charge (both are 1). Suppose the proton decays through a channel that changes baryon number. Then the world must contain a species lighter than the proton (938.272 MeV) whose baryon number is not equal to its electric charge. So the light spectrum cannot consist only of particles with B = Q, such as charged baryons with B = Q = 1 or neutral mesons with B = Q = 0. Some lighter particle has to carry charge without matching baryon number (the positron does this: B = 0, Q = 1), or carry baryon number without matching charge.

A decaying proton is not enough for this. Baryon violation is what forces it. There is a world where the proton does decay, through a channel that conserves both charge and baryon number, and the result fails there (theorem `needs`).

## How it follows from the hypothesis
1. The hypothesis gives a channel F where the proton's rate is positive and Σ_F B ≠ B(p) = 1.
2. That rate is positive, so charge conservation gives Σ_F Q = Q(p) = 1. The kinematic condition gives Σ_F m < m_p = 938.272.
3. Masses are nonnegative, so no product weighs more than the total: m(a) ≤ Σ_F m < 938.272 for every a in F (lemma `le_sum_map`, by induction on the multiset).
4. Suppose, for contradiction, that every species lighter than the proton has B = Q. Then every product in F has B = Q, so Σ_F B = Σ_F Q, with the integer sum cast to ℚ (lemma `sum_cast_eq`, by induction).
5. Then Σ_F B = 1 = B(p), which contradicts step 1.

## Why the hypothesis is needed
In `altWorld` the proton decays as p → X⁺ Y⁰. X has mass 500 MeV, Q = 1 and B = 1. Y has mass 100 MeV, Q = 0 and B = 0. The channel conserves charge, has two bodies and is kinematically allowed, and the proton's survival probability still goes to 0. But baryon number is conserved, and every species in this world has B = Q, so the Result fails. Baryon violation is the only part of the hypothesis missing in that world, so it is the part the Result depends on.

```lean
/-- Some species lighter than the proton (938.272 MeV) has baryon number different from its
electric charge. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, w.mass a < 938.272 ∧ w.baryon a ≠ (w.charge a : ℚ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says: some species lighter than 938.272 MeV has B ≠ Q. The English headline and Result section say the same thing. The extra text (the positron example, the counterexample world) only explains; it doesn't claim more. One problem: the write-up cites a theorem `needs` and an `altWorld` that are not in the Lean shown. The checked file only has `sat` and `notAlways`, which show the hypothesis can hold and can fail. The "why the hypothesis is needed" argument has not been verified as presented.
- **From the wild part.** The decay half of the hypothesis is never used. Only the baryon-violation half matters, and it is used in a trivial way. The proton has B = Q = 1. Charge is conserved by assumption. So the channel F has Σ_F B ≠ 1 = Σ_F Q. That means Σ_F (B − Q) ≠ 0, so some product has B ≠ Q. Kinematics plus nonnegative masses then make that product lighter than the proton. The whole thing is a pigeonhole on a sum: "B is violated while Q is conserved" restated as "B − Q is not conserved, so some light product carries B − Q ≠ 0". There is no physical content beyond the modelling axioms and that bookkeeping. If Q were not conserved, the Result would just as easily come from charge violation. That shows the Result is about B − Q, not about protons decaying.
- **Novelty.** This is textbook physics. The proton is the lightest baryon, so any decay must break B. Charge conservation then forces a light non-baryon carrying the +1 charge, such as the positron in p → e⁺π⁰. GUT operators conserve B − L, and the positron channel is the standard one experiments search for. Searched "proton lightest baryon charge conservation proton decay must produce lepton positron…". Sources: [Wikipedia: Proton decay](https://en.wikipedia.org/wiki/Proton_decay), [HyperPhysics: Conservation of Baryon Number](https://hyperphysics.phy-astr.gsu.edu/hbase/Astro/wcbar.html), [DUSEL Theory White Paper, arXiv:0810.4551](https://arxiv.org/pdf/0810.4551), [Big Think on proton decay](https://bigthink.com/hard-science/will-protons-last-forever-why-scientists-are-searching-for-signs-of-decay/).
- **Verdict.** Not worth keeping. The hypothesis is barely used and the result is already known.
