# A decaying proton forces a positively charged particle and a non-positively charged particle whose combined mass is below the proton mass

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [067-a-decaying-proton-forces-a-positively-charged-particle-and-a-try3.lean](067-a-decaying-proton-forces-a-positively-charged-particle-and-a-try3.lean)

## Result
If every proton eventually decays, the particle spectrum must contain two species b and c with these properties:
- b has positive electric charge,
- c has zero or negative electric charge,
- mass(b) + mass(c) < m_p = 938.272 MeV.

So a decaying proton is not the lightest positively charged state. It also needs a lighter partner that is neutral or negative, and the two together fit under the proton mass. In the familiar picture these are e⁺ together with π⁰ or a neutrino, but the result does not depend on what the decay channels are.

## How it follows from the hypothesis
1. Some decay channel F has a positive rate. If none did, every rate would be 0 because rates are nonnegative. The width would then be 0 and the survival probability would be exp(0) = 1 at every time. That contradicts survival tending to 0.
2. Because F has positive rate, it has at least 2 bodies, its total charge is the proton's charge (+1), and its total mass is below m_p.
3. F contains some b with charge > 0. Otherwise every charge is ≤ 0, so the total charge is ≤ 0, not 1.
4. F contains some c with charge ≤ 0. Otherwise every charge is ≥ 1, so the total charge is at least the number of bodies, which is ≥ 2, not 1.
5. b ≠ c, because their charges have opposite signs. So b and c are two distinct members of F. Masses are nonnegative, so mass(b) + mass(c) is at most the total mass of F, which is below m_p.

## Why the hypothesis is needed
Take a world whose only species is the proton (charge +1) and which has no decay channels. All the modelling axioms hold. Every species has positive charge, so no c with charge ≤ 0 exists and Result fails. What produces the two light particles is the fact that the proton actually decays. The axioms alone do not.

```lean
/-- There is a positively charged species `b` and a neutral-or-negative species `c`
whose combined mass is below the proton mass. -/
def Result (w : World) : Prop :=
  ∃ b c : Fin w.n, 0 < w.charge b ∧ w.charge c ≤ 0 ∧ w.mass b + w.mass c < w.mass w.proton
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English says the same thing as `Result`: there is a species b with positive charge and a species c with charge ≤ 0, and mass(b) + mass(c) < m_p. The comment that "a decaying proton is not the lightest positively charged state" follows from that, because masses are nonnegative. The talk of e⁺ with π⁰ or ν is only a gloss. Nothing claimed goes beyond `Result`.
- **Not from the wild part, for two reasons.**
  1. The baryon-violation conjunct (`∃ F, rate > 0 ∧ ΔB ≠ 0`) is never used. The proof only uses the first conjunct to get some channel with positive rate. Baryon number plays no part in the derivation, so the wild physics is just decoration.
  2. What is left is generic decay kinematics built into the modelling axioms. Take any particle with charge +1 that has an open channel with at least two bodies, conserved charge and a kinematically allowed final state. That channel must contain a positively charged product and a product with charge ≤ 0, both lighter than the parent, and that's just counting. The same argument works for π⁺ → μ⁺ν, K⁺ → π⁺π⁰ and so on. "The proton decays" here only means "the proton has some allowed decay". The lemma is the same for every unstable charged particle, so it says nothing particular about GUT-style proton decay.
- **It is true in the real world whatever happens to the proton.** e⁺ (0.511 MeV) together with ν or π⁰ already satisfies `Result`. In the actual spectrum the conclusion holds whether or not protons decay, so it doesn't test or follow from the hypothesis in any physically meaningful way.
- **The "why the hypothesis is needed" section is weak.** Its counterexample is a world with only one species. That shows the axioms are logically independent of `Result`, not that the wild claim matters. Any world with a decaying positive particle, whether or not baryon number is violated, gives the same conclusion.
- **Novelty.** This is textbook material. Proton decay must go to lighter, charge-conserving final states such as e⁺π⁰, and stability is normally explained by the proton being the lightest baryon under conserved B, not by charge. One search confirmed that the standard references treat the charge and kinematic constraints as routine: [Wikipedia: Proton decay](https://en.wikipedia.org/wiki/Proton_decay), [DUSEL Theory White Paper](https://arxiv.org/pdf/0810.4551), [Strassler: why some particles don't decay](https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/).
- **Verdict:** don't keep it.
