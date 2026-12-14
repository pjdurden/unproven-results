# A decaying proton requires a lighter positively charged particle and a particle below half the proton mass

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [067-a-decaying-proton-requires-a-lighter-positively-charged-part-try3.lean](067-a-decaying-proton-requires-a-lighter-positively-charged-part-try3.lean)

## Result
In any World where the hypothesis holds, two kinds of particle must exist:

1. a species with positive electric charge that is strictly lighter than the proton (below 938.272 MeV);
2. a species lighter than half the proton mass (below 469.136 MeV).

So the proton cannot be the lightest positively charged particle. The spectrum must also hold something well below the proton scale. Where these particles show up is decided by charge conservation, two-body kinematics and the proton's own mass. The species list does not decide it.

## How it follows from the hypothesis
1. The second part of the hypothesis gives an open proton channel F with `0 < rate proton F`.
2. Since the channel has positive rate, the World axioms apply to F:
   - charge conservation gives `Σ_F charge = charge(proton) = 1`;
   - kinematics gives `Σ_F mass < 938.272`;
   - the two-body axiom gives `card F ≥ 2`.
3. A multiset of integers with a positive sum has a positive member. So some `a ∈ F` has `charge a > 0`.
4. Masses are nonnegative, so a member's mass is at most the sum of the masses. That gives `mass a ≤ Σ_F mass < 938.272`, which is item 1.
5. Suppose every member of F had mass at least 469.136. Then `Σ_F mass ≥ card F · 469.136 ≥ 2 · 469.136 = 938.272`, which contradicts step 2. So some member `b` has `mass b < 469.136`, which is item 2.

## Why the hypothesis is needed
Take the World with a single species, the proton itself, and no decay channels. It meets every modelling axiom, but no species is lighter than the proton, let alone below 469.136 MeV, so Result fails. The axioms alone never force a light species. The light, positively charged spectrum appears only because some proton decay channel is open.

```lean
/-- The particle spectrum contains a positively charged species lighter than the proton
(938.272 MeV) and some species lighter than half the proton mass (469.136 MeV). -/
def Result (w : World) : Prop :=
  (∃ a, 0 < w.charge a ∧ w.mass a < 938.272) ∧ (∃ b, w.mass b < 469.136)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline and items 1–2 say exactly what `Result` says: there is a species with `charge > 0` and `mass < 938.272`, and a species with `mass < 469.136`. "Proton cannot be the lightest positively charged particle" is a direct restatement of item 1. The sentence "Where these particles show up is decided by charge conservation…" is commentary, not an extra claim, though it is misleading (see below).
- **FROM_WILD: NO.** The wild part of the hypothesis is baryon-number violation, and the proof never uses it. The derivation needs only one fact from the hypothesis: some proton channel F has `0 < rate proton F`. Everything else comes from the modelling axioms `charge_cons`, `kinematic`, `two_body` and `mass_nonneg`, plus a pigeonhole step (if the sum is below 2·(m_p/2), some member is below m_p/2). The baryon conjunct `(F.map baryon).sum ≠ baryon proton` and the survival→0 conjunct are both dead weight. The same `Result` would hold for any unstable particle of charge +1 in this World, including a baryon-conserving decay like p → n e⁺ ν in a world where the neutron is lighter. So the hypothesis is used only in a trivial, instantiated way: "the proton has some open decay channel." The "Why the hypothesis is needed" section shows only that *some* decay is needed, not that baryon violation is. The English also oversells this when it says the conclusion rests on "charge conservation, two-body kinematics and the proton's own mass." Those are assumptions built into the model, not the wild claim.
- **Physics content.** "A particle can only decay into lighter states whose charges sum to its own" is textbook kinematics plus charge conservation. The m/2 bound is the trivial pigeonhole step for a final state with at least two bodies. Nothing here is specific to GUTs or proton decay.
- **NOVELTY: KNOWN.** Search: "proton decay requires lighter positively charged particle charge conservation kinematics." Wikipedia's Proton decay page says a proton "can only decay into lighter particles" and that any decay "must conserve electric charge." The canonical channel is p → e⁺π⁰. Strassler explains the same lightest-charged-particle stability logic for the electron.
- **Verdict:** not worth keeping. It is a correct but trivial consequence of the model's decay axioms and is independent of baryon-number violation.

Sources:
- [Proton decay – Wikipedia](https://en.wikipedia.org/wiki/Proton_decay)
- [Strassler – Most particles decay, yet some don't](https://profmattstrassler.com/articles-and-posts/particle-physics-basics/why-do-particles-decay/most-particles-decay-yet-some-dont/)
- [DUSEL Theory White Paper (arXiv:0810.4551)](https://arxiv.org/pdf/0810.4551)
