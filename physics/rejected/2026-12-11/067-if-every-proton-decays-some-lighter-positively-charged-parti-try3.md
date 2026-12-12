# If every proton decays, some lighter positively charged particle never decays

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [067-if-every-proton-decays-some-lighter-positively-charged-parti-try3.lean](067-if-every-proton-decays-some-lighter-positively-charged-parti-try3.lean)

## Result
Suppose the proton's survival probability goes to 0. Then the world must contain a species that is lighter than the proton (938.272 MeV), has positive electric charge, and is absolutely stable: its survival probability is exactly 1 at every time t. So the decay of all ordinary protons forces the existence of a charged particle that lasts forever. Charge cannot evaporate the way baryon number does; it is pushed down into a lightest charged particle that has nowhere to go.

## How it follows from the hypothesis
1. **The proton's width is positive.** Width is a sum of nonnegative rates, so it is at least 0. If it were 0, survival would be exp(0) = 1 at all times, and the constant 1 cannot tend to 0. So the width is strictly positive.
2. **Some proton decay channel is open.** A positive sum of rates over the finite channel set must have a positive term. So there is a channel F with rate(p, F) > 0.
3. **A decaying positively charged particle has a lighter positively charged product.** Take any species a with charge(a) > 0 and an open channel F. Charge conservation gives sum over F of charge = charge(a) > 0. If every product had charge at most 0, that sum would be at most 0. So some product c has charge(c) > 0. Masses are nonnegative, so mass(c) is at most the total product mass, and kinematics makes that total smaller than mass(a). So mass(c) < mass(a).
4. **There is a positively charged species lighter than the proton.** Apply step 3 to the proton (charge 1) and the channel from step 2. This gives a species b with charge(b) > 0 and mass(b) < 938.272.
5. **Take the lightest positively charged species.** The set of species with positive charge is finite, and by step 4 it is not empty. Pick a species a in it with the smallest mass. Then mass(a) ≤ mass(b) < 938.272.
6. **That lightest species is absolutely stable.** If some channel of a had a positive rate, step 3 would give a positively charged species lighter than a, which contradicts the choice of a. So every rate of a is 0 (rates are nonnegative), its width is 0, and survival(a, t) = exp(-(0·t)) = 1 for every t.

## Why the hypothesis is needed
Look at a world that contains only the proton and has no decay channels. All the modelling axioms hold, but no species is lighter than 938.272 MeV, so Result fails. This is the theorem `needs`. The proof of `main` uses the claim that every proton eventually decays (survival tends to 0) to get an open proton channel. That channel is what forces a lighter charged species to exist at all. Without the decay claim, the proton can be the lightest charged particle and nothing below it is required.

```lean
/-- Some species lighter than the proton has positive electric charge and is absolutely
stable: its survival probability equals 1 at all times. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, w.mass a < 938.272 ∧ 0 < w.charge a ∧ ∀ t : ℝ, survival w a t = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English claim matches Result: there is a species lighter than 938.272 MeV, with positive charge, whose survival is 1 at all times. The English is not stronger than the Lean statement.

FROM_WILD fails for three reasons:
1. **The wild part is never used.** The proof uses only the first conjunct, that proton survival tends to 0. In the model that just means the proton has at least one open decay channel. The second conjunct, baryon-number violation, which is the actual GUT claim, plays no part. If the proton decayed through some baryon-conserving channel, the same theorem would still go through.
2. **The rest comes from the model's own assumptions.** Charge conservation, the kinematic rule that products are lighter, non-negative masses and a finite list of species give "any decaying positive particle leaves a lighter positive product." From there it follows that the lightest positively charged particle is stable. This is the textbook argument for why the electron is stable. The hypothesis is used only to guarantee that some positively charged species lighter than the proton exists. That is a trivial use, which the referee rules count against the claim.
3. **It says nothing new about real physics.** The real world already has a stable light charged particle (e⁺/e⁻), whether or not protons decay. "Charge is pushed down into a lightest charged particle" is a standard result and doesn't depend on proton decay.

**Novelty:** Physics Today and Strassler both give the "lightest charged particle is stable because of charge conservation" argument. Borexino tests it experimentally. The argument is decades old.

Sources:
- [Physics Today: how long does an electron live](https://physicstoday.aip.org/news/how-long-does-an-electron-live)
- [Strassler: most particles decay yet some don't](https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/)
- [APS Physics synopsis (Borexino electron decay limits)](https://physics.aps.org/articles/v8/s138)
- [Physics Forums: Do Electrons and Positrons Have a Finite Lifetime?](https://www.physicsforums.com/threads/do-electrons-positrons-decay.617778/)

**Verdict:** Not worth keeping.
