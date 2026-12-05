# If every proton eventually decays, a positively charged species lighter than the proton must exist

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [067-if-every-proton-eventually-decays-a-positively-charged-speci-try3.lean](067-if-every-proton-eventually-decays-a-positively-charged-speci-try3.lean)

## Result
Suppose every proton eventually decays. Then the world must contain a species with positive electric charge and a mass strictly below the proton's 938.272 MeV. So the proton cannot be the lightest positively charged particle.

This mirrors the textbook argument for why the electron is stable: charge conservation forbids the lightest charged particle from decaying. Run in reverse, a decaying proton needs a lighter positive charge for its charge to go to. The positron is the standard example. The Result requires only that some such carrier exists and gives no particular particle.

## How it follows from the hypothesis
1. The width is a finite sum of nonnegative rates, so it is nonnegative. If it were 0, the survival probability would be exp(0) = 1 at every time and could not tend to 0. Because the hypothesis says protons eventually decay, the proton's width is strictly positive.
2. A positive finite sum of nonnegative terms has a positive term. So some channel F has a positive rate for the proton.
3. Charge conservation on that open channel says the charges of the products add up to the proton charge, which is 1.
4. A multiset of integers with a positive sum has a positive member. So some product b in F has charge(b) > 0.
5. All masses are nonnegative, so each product's mass is at most the total mass of the products. The kinematic condition makes that total strictly less than the proton mass. Therefore mass(b) < mass(proton).

## Why the hypothesis is needed
Take a world made only of the proton: one species, no decay channels, all rates 0. It satisfies every modelling assumption. It has no positively charged species lighter than the proton, so the Result fails there. The conclusion comes from proton instability alone (step 1). The claim that every proton eventually decays forces the width to be positive, and that is what makes a lighter positive charge carrier necessary.

```lean
/-- Some species carries positive electric charge and is strictly lighter than the proton. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.n, 0 < w.charge b ∧ w.mass b < w.mass w.proton
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim and `Result` say the same thing: some species has positive charge and mass below 938.272 MeV. The English does not claim more. Calling the positron "the standard example" is only commentary.
- **Not from the wild part.** The wild part of the hypothesis is baryon-number violation, and the derivation never uses that second conjunct. It uses only "survival → 0," which just says the proton's total decay width is positive. Charge conservation and the kinematic assumption then do all the work. Those are modelling assumptions, and they give a general lemma: any species with positive charge and a positive width has a lighter species with positive charge. Nothing in the proof depends on this being a proton, a baryon or a GUT process. The same argument works for a π⁺, a K⁺ or a muon. So the proton is just a plugged-in example of the lemma. The "Why the hypothesis is needed" section only shows that some instability is needed, not that the GUT claim is. Also, in the real world the positron already exists, so the conclusion is trivially true there and needs no hypothesis.
- **Novelty.** This is the textbook argument that the lightest charged particle is stable (why the electron doesn't decay), run in the contrapositive direction. It is standard in introductory particle physics. The search found it stated directly: "for an electron to decay there must be lighter particles which can carry the electric charge." The sources also contrast this with the proton, whose stability depends on baryon number, not on charge. That shows the interesting part of the hypothesis is exactly the part the Result never touches.
- **Verdict:** not worth keeping. It is a trivial corollary of the modelling assumptions and a known fact.
- **Search:** "charge conservation lightest charged particle stable electron proton decay requires lighter positive particle positron."
- **Sources:** [Physics Today: How long does an electron live](https://physicstoday.aip.org/news/how-long-does-an-electron-live); [Strassler: Most particles decay, yet some don't](https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/); [PhysicsForums: Do electrons/positrons decay](https://www.physicsforums.com/threads/do-electrons-positrons-decay.617778/); [APS Physics: Borexino electron decay test](https://physics.aps.org/articles/v8/s138)
