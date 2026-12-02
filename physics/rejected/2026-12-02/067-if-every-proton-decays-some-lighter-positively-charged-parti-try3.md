# If every proton decays, some lighter positively charged particle can never decay

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [067-if-every-proton-decays-some-lighter-positively-charged-parti-try3.lean](067-if-every-proton-decays-some-lighter-positively-charged-parti-try3.lean)

## Result
Suppose every proton eventually decays. Then the world must contain a species with all three of these properties:
- its electric charge is positive,
- it is strictly lighter than the proton (below 938.272 MeV),
- it never decays: its survival probability is 1 at all times.

So proton decay cannot remove all charged matter. The proton's positive charge has to pass down to lighter positive particles, and that chain has to end at one that never decays.

## How it follows from the hypothesis
1. **The proton's total width is strictly positive.** Suppose the width W were at most 0. Then for every t ≥ 0 we would have -(W t) ≥ 0, so survival(t) = exp(-(W t)) ≥ 1. But the survival probability tends to 0, so it is below 1/2 for all large t. That is a contradiction.
2. **Some channel is open.** The width is a finite sum of nonnegative rates and it is positive. So some channel F has a positive proton decay rate.
3. **A decay of a positive particle always produces a lighter positive particle.** Take any decay a → F with positive rate, where a has positive charge. Charge is conserved, so the charges in F add up to charge(a) > 0. So some product c has positive charge. All masses are nonnegative, so mass(c) is at most the total mass of F. The decay is kinematically allowed, so that total is below mass(a). This step uses two small lemmas, both proved by induction on multisets: a sum of nonpositive terms is nonpositive, and any single nonnegative term is at most the sum.
4. **The candidate set is nonempty.** Apply step 3 to the proton's open channel. This gives a positive species lighter than 938.272 MeV. So the finite set S of positively charged species lighter than the proton is not empty.
5. **The lightest member of S never decays.** Let b be a member of S with the smallest mass. Suppose some channel had a positive rate for b. Then step 3 would give a positive species d with mass(d) < mass(b) < 938.272. That puts d in S and makes it lighter than b, which contradicts the choice of b. So every rate for b is 0, its width is 0, and survival(b, t) = exp(0) = 1 for all t.

## Why the hypothesis is needed
Take a world with a single species: a proton with no decay channels. Every modelling assumption holds trivially, including charge conservation and the kinematic condition. But this world has no species lighter than the proton, so the Result fails. The only thing that forces a stable, lighter, positively charged particle to exist is that the proton really does decay (step 1, from survival tending to 0).

```lean
/-- Some positively charged species lighter than the proton is absolutely stable:
its survival probability equals 1 at every time. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.n, 0 < w.charge b ∧ w.mass b < 938.272 ∧ ∀ t : ℝ, survival w b t = 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim says the same thing as `Result`: some species has positive charge, is lighter than 938.272 MeV, and has survival = 1 for all t. One sentence goes slightly beyond `Result`: "proton decay cannot remove all charged matter." `Result` only says one positive species is stable. It says nothing about whether any of that species is actually present, so the sentence is commentary rather than an extra claim. That is not enough to fail the match.
- **FROM_WILD.** The answer is NO for these reasons:
  - The proof uses only the first conjunct of `Hypothesis`: survival → 0, which gives the proton a positive width. The conjunct that makes the hypothesis wild, baryon-number violation, is never used. The English "Why the hypothesis is needed" section admits this when it says the only thing doing the work is that the proton decays.
  - The proof would go through just as well if the proton decayed while conserving baryon number, or if the model had no `baryon` field at all. In that sense the hypothesis is only decorative.
  - What actually carries the result is the modelling assumptions: charge conservation, the kinematic condition (products are lighter), nonnegative masses, and finitely many species. Together they give a descent argument. A positive particle can only decay into something containing a lighter positive particle, and a finite set has a lightest member, so that member is stable. This is a theorem about the toy framework, triggered by "the proton has some decay channel."
  - Physically, this is the textbook argument for why the electron is stable. The lightest charged particle cannot decay because charge is conserved and nothing lighter carries charge. The decay p → e⁺π⁰ already presupposes a stable positron.
  - The model is also missing antiparticles and bound or composite states, so the result says nothing about the hypothesis's physical consequence that "matter evaporates."
- **NOVELTY.** One search ("lightest charged particle is stable charge conservation electron stability…") found standard sources. They state that electron stability is a necessary consequence of charge conservation because every lighter particle is neutral. They also note that, by contrast, the proton's stability depends on baryon number, which is exactly the part this result never uses.
- **Verdict:** Not worth keeping. The result is a known consequence of charge conservation plus kinematics, and the wild part of the hypothesis plays no role in it.

Sources:
- [Physics Today – How long does an electron live](https://physicstoday.aip.org/news/how-long-does-an-electron-live)
- [Strassler – Most particles decay, yet some don't](https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/)
- [Borexino test of electric charge conservation (arXiv:1509.01223)](https://arxiv.org/pdf/1509.01223)
- [PhysicsForums – What regulates the stableness of lighter particle?](https://www.physicsforums.com/threads/what-regulates-the-stableness-of-lighter-particle.601675/)
