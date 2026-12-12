# Proton decay requires a lighter positively charged species

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [067-proton-decay-requires-a-lighter-positively-charged-species-try1.lean](067-proton-decay-requires-a-lighter-positively-charged-species-try1.lean)

## Result
If the proton decays and its decay violates baryon number, the world must contain some other particle species that has positive electric charge and is lighter than the proton. In the real world this role is played by the positron (or the positive muon).

The Lean statement: there is a species `b` with `b ≠ proton`, `0 < charge b` and `mass b < mass proton`.

## How it follows from the hypothesis
1. The hypothesis supplies an open proton decay channel `F` with `0 < rate proton F`.
2. Charge conservation gives `(F.map charge).sum = charge proton = 1`.
3. If every product in `F` had charge `≤ 0`, the total charge would be `≤ 0` (lemma `sum_nonpos_of`, proved by multiset induction). That contradicts step 2, so some product `b ∈ F` has `0 < charge b`.
4. Masses are nonnegative, so the mass of any one product is at most the total mass of the products (lemmas `sum_nonneg_of` and `le_sum_of_mem`).
5. The decay is kinematically allowed: the products' total mass is less than the proton's mass. So `mass b < mass proton`.
6. That strict inequality also shows `b ≠ proton`: if they were equal, step 4 would give `mass proton ≤ total mass of products < mass proton`.

## Why the hypothesis is needed
Take a world with a single species, the proton, and no decay channels. It satisfies every modelling assumption. It has no other species at all, so no lighter positively charged particle exists and Result fails. In a world where the proton cannot decay, nothing forces such a particle to exist.

```lean
/-- Some species other than the proton is positively charged and lighter than the proton. -/
def Result (w : World) : Prop :=
  ∃ b : Fin w.n, b ≠ w.proton ∧ 0 < w.charge b ∧ w.mass b < w.mass w.proton
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says what `Result` says: there is a species b ≠ proton with charge > 0 and mass < mass(proton). Naming the positron or μ⁺ as the real-world example is only commentary.
- **Why FROM_WILD is NO.** The wild part of the hypothesis is baryon-number violation, and the proof never uses it. The `(F.map baryon).sum ≠ baryon proton` conjunct is decorative. The survival/Tendsto conjunct is also unused.
  - The only thing the proof uses is that some channel F has `0 < rate proton F`. With that one fact, the modelling assumptions do all the work: `charge_cons` gives total product charge 1, `kinematic` puts the products' total mass below the proton's, and `mass_nonneg` makes each product lighter than that total.
  - So the result is really a general lemma about the modelling assumptions: any charge-+1 species that decays at all must have a lighter positively charged product. That holds for any decaying particle, with or without baryon violation.
  - The "why the hypothesis is needed" argument only shows that you need *some* decay channel. It doesn't show you need the wild part. It amounts to the special case "a particle that decays has lighter decay products."
- **Why NOVELTY is KNOWN.** This is textbook physics. A proton's decay products must carry net charge +1. The same charge-conservation argument is the standard explanation of why the electron is stable: it is the lightest charged particle, so it has nothing lighter to decay into. It is also why p → e⁺π⁰ is the standard channel physicists search for.
  - Search used: "proton decay charge conservation requires lighter positively charged particle positron electron stability".
  - Sources: [Wikipedia: Proton decay](https://en.wikipedia.com/wiki/Proton_decay), [Strassler on electron stability](https://profmattstrassler.com/?p=1333), [Big Think: will protons last forever](https://bigthink.com/hard-science/will-protons-last-forever-why-scientists-are-searching-for-signs-of-decay/), [DUSEL Theory White Paper, arXiv:0810.4551](https://arxiv.org/pdf/0810.4551), [arXiv:1205.4882](https://arxiv.org/pdf/1205.4882)
- **Verdict:** not worth keeping.
