# If the proton decays, it is not the lightest positively charged particle

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [067-if-the-proton-decays-it-is-not-the-lightest-positively-charg-try3.lean](067-if-the-proton-decays-it-is-not-the-lightest-positively-charg-try3.lean)

## Result
In any World where the hypothesis holds, some species has positive electric charge and is strictly lighter than the proton (lighter than 938.272 MeV).

This turns around the textbook argument for why the electron is stable. Charge conservation together with kinematics means the lightest charged particle can never decay. So if every proton eventually decays, something positively charged has to be lighter than the proton for it to decay into. The model never names the positron or any other light charged state. The decay alone forces one to exist.

## How it follows from the hypothesis
1. The total width of the proton is a sum of nonnegative rates, so it is at least 0.
2. Suppose the width were 0. Then the survival probability is exp(0) = 1 at every time, a constant function. It tends to 1, and limits are unique, so it cannot also tend to 0. That contradicts the first conjunct ("every proton eventually decays"). So the width is strictly positive.
3. A strictly positive sum over the finite channel set must have a strictly positive term. So some channel F has a positive proton decay rate.
4. Charge conservation on F says the product charges add up to the proton's charge, which is 1. If every product had charge at most 0, the sum would be at most 0. So some product a has charge greater than 0.
5. Split F as a plus the remaining products. The remaining masses are nonnegative, so the mass of a is at most the total mass of the products. By the kinematic condition that total is below the proton mass. So a is positively charged and lighter than the proton.

## Why the hypothesis is needed
Take a world containing only the proton, with no decay channels. Every rule of the model holds, and the only positively charged species is the proton, which is not lighter than itself. So Result fails there. Only the fact that the proton actually decays (positive width, which comes from survival tending to 0) brings a lighter charged species into existence.

```lean
/-- Some species carries positive electric charge and is strictly lighter than the proton. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, 0 < w.charge a ∧ w.mass a < w.mass w.proton
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** "Not the lightest positively charged particle" means the same as "some species with positive charge is strictly lighter than the proton." The English adds nothing beyond Result.
- **What the proof actually uses.** Only the first conjunct (survival tends to 0, so the width is positive, so some channel is open) plus the modelling axioms `charge_cons`, `kinematic` and `mass_nonneg`. The wild part, baryon-number violation (the second conjunct), plays no role. The baryon field never appears in the proof.
- **The result holds for any decaying particle.** In this model, any unstable species with charge +1 must have a lighter positively charged species. It's a general consequence of charge conservation and kinematics, not something special to proton decay or GUTs. Swap the proton for a π⁺ or a muon and the same "theorem" holds.
- **It's the textbook argument run backwards.** This is the standard stability argument (the lightest charged particle can't decay) in contrapositive form, as the write-up itself says. It's an elementary result, not a new one.
- **It says nothing about real particles.** In the real world the positron already exists, so the Result tells us nothing new, and nothing in it can be tested against proton-decay data.
- **The wild hypothesis is decorative.** The counterexample only shows that "the proton decays at all" is needed. It does not show that baryon violation is needed.
- **Verdict:** not worth keeping.
- **Search:** "lightest charged particle stable charge conservation electron stability proton decay positron lighter". The results confirm this is the standard explanation of electron stability.

Sources:
- [Strassler – Most particles decay, yet some don't](https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/)
- [Physics Today – How long does an electron live](https://physicstoday.aip.org/news/how-long-does-an-electron-live)
- [PhysicsForums – Do electrons and positrons have a finite lifetime?](https://www.physicsforums.com/threads/do-electrons-and-positrons-have-a-finite-lifetime.617778/)
- [UOregon glossary – Electron](https://pages.uoregon.edu/jschombe/glossary/electron.html)
