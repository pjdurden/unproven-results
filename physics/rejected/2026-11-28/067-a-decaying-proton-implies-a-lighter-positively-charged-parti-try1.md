# A decaying proton implies a lighter positively charged particle

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [067-a-decaying-proton-implies-a-lighter-positively-charged-parti-try1.lean](067-a-decaying-proton-implies-a-lighter-positively-charged-parti-try1.lean)

## Result
In any world where the hypothesis holds, the proton is not the lightest positively charged particle. Some other species has strictly positive electric charge and a mass strictly below the proton's 938.272 MeV.

The world's axioms never say that such a particle exists. The proton could be the only charged species. The result therefore says that proton decay requires the particle spectrum to contain a light charged particle, such as a positron or a positive muon, that can carry the proton's charge away.

## How it follows from the hypothesis
1. The hypothesis supplies a channel `F` with `0 < rate proton F`, meaning the proton actually decays through it.
2. Charge conservation on that channel gives `(F.map charge).sum = charge proton = 1`.
3. A multiset of integers whose sum is positive must contain a positive element. If every element were at most 0, the sum would be at most 0; this is proved by induction on the multiset. So some product `a ∈ F` has `0 < charge a`.
4. All masses are nonnegative, so a single product weighs no more than the total mass of the products. Write `F = a ::ₘ t` and use the fact that `t`'s mass sum is nonnegative (also proved by induction). This gives `mass a ≤ (F.map mass).sum`.
5. The kinematic condition gives `(F.map mass).sum < mass proton`. So `mass a < mass proton`.
6. This makes `a ≠ proton`, since otherwise `mass proton < mass proton`.

## Why the hypothesis is needed
Take a world with a single species, the proton, and no decay channels. It satisfies every modelling axiom. Its only species is the proton itself, so no particle is strictly lighter than the proton and the Result fails. The light charged particle in the Result is there only because the hypothesis demands an open channel for the proton to decay into.

```lean
/-- Some species other than the proton is positively charged and strictly lighter than the proton. -/
def Result (w : World) : Prop :=
  ∃ a : Fin w.n, a ≠ w.proton ∧ 0 < w.charge a ∧ w.mass a < w.mass w.proton
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: I'd drop this. It's a true but trivial consequence of the modelling assumptions.

- **MATCH:** The English says what Result says. The figure "below 938.272 MeV" comes from `proton_mass`. "Positron or positive muon" is only an example and doesn't claim more than Result does.
- **FROM_WILD:** The proof never uses the wild part of the hypothesis. It doesn't use baryon-number violation, which is the second conjunct. It doesn't use the survival limit either, which is the first conjunct. All it needs is one channel with `0 < rate proton F`, plus the assumptions `charge_cons`, `kinematic` and `mass_nonneg`. It goes through the same way for a decay that conserves baryon number, or for the decay of any positively charged species at all. The general statement is "an unstable charged particle needs a lighter particle with charge of the same sign". After that, the argument is just "a positive sum has a positive term" and "one term is at most a sum of nonnegative terms". The hypothesis only serves to supply an open decay channel. Its GUT content contributes nothing.
- **NOVELTY:** This is the textbook argument from charge conservation and kinematics. It is the same reasoning that makes the electron stable, since it is the lightest charged particle. And any list of proton decay modes shows that a lighter positive particle (e⁺, μ⁺, π⁺/K⁺) has to appear among the products. Search: "proton decay charge conservation requires lighter positively charged particle positron electron stability lightest charged particle".
  - [Electron Decay (hep-th/0312325)](https://arxiv.org/pdf/hep-th/0312325)
  - [Proton decay – Wikipedia](https://en.wikipedia.com/wiki/Proton_decay)
  - [Big Think: is the proton stable or unstable](https://bigthink.com/starts-with-a-bang/proton-stable-or-unstable/)
  - [Big Think: how certain are we that protons don't decay](https://bigthink.com/starts-with-a-bang/how-certain-are-we-that-protons-dont-decay/)
