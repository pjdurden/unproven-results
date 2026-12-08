# A decaying proton means a lighter positively charged particle exists

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [067-a-decaying-proton-means-a-lighter-positively-charged-particl-try1.lean](067-a-decaying-proton-means-a-lighter-positively-charged-particl-try1.lean)

## Result
If protons decay through a baryon-violating channel, the world must contain a species with positive electric charge that is strictly lighter than the proton (938.272 MeV). So the proton cannot be the lightest positively charged particle. In the usual argument, charge conservation keeps the lightest charged particle stable. Proton decay is only possible because something lighter can carry the proton's charge away.

## How it follows from the hypothesis
1. The hypothesis gives an open proton decay channel `F` with `0 < rate proton F`. Only this baryon-violating channel is used. The survival-probability part plays no role.
2. Charge conservation for this channel says that the charges of the products in `F` sum to the proton's charge, which is 1.
3. A multiset of integers with a positive sum has a positive member (lemma `exists_pos_of_sum_pos`, proved by induction on the multiset). So some product `c ∈ F` has `charge c > 0`.
4. Masses are nonnegative, so each product's mass is at most the total mass of the products (lemmas `sum_nonneg'` and `le_sum_of_mem_nonneg`, proved by induction).
5. The kinematic condition says the total product mass is below the proton mass, 938.272 MeV. So `mass c < 938.272`.

## Why the hypothesis is needed
Take a world whose only species is the proton and which has no decay channels. All the World axioms hold, but no positively charged species is lighter than 938.272 MeV, so the Result fails (`needs`). Without an actual open proton decay channel, nothing forces a lighter charged particle to exist.

```lean
/-- Some positively charged species is strictly lighter than the proton (938.272 MeV). -/
def Result (w : World) : Prop :=
  ∃ c : Fin w.n, 0 < w.charge c ∧ w.mass c < 938.272
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: This is not worth keeping. The English claim matches Result: some species has positive charge and mass below 938.272 MeV. But the proof never uses the wild part of the hypothesis. The baryon-violation conjunct (`(F.map baryon).sum ≠ baryon proton`) and the survival-probability conjunct are both thrown away. The proof only uses "the proton has a channel with positive rate", together with the modelling axioms `charge_cons`, `kinematic` and `mass_nonneg`. Any open proton decay channel would give the same result, baryon-conserving or not. So Result is just what charge conservation plus kinematics say about any decay of a particle with charge +1: some product must be lighter and positively charged. That is a tautology of the toy model's axioms, not a consequence of protons decaying. It is also textbook physics. Particles lighter than the proton that carry positive charge exist (the positron, π⁺, μ⁺), so p → e⁺π⁰ is kinematically allowed and charge-conserving. The proton is kept stable only by baryon number, while the electron is kept stable because it is the lightest negatively charged particle. Wikipedia's proton-decay article and standard reviews state this. The `needs` countermodel only shows that the model needs some decay channel. It does not show that baryon violation does any work.

Sources:
- [Proton decay (Wikipedia)](https://en.wikipedia.org/wiki/Proton_decay)
- [Big Think: is the proton stable or unstable](https://bigthink.com/starts-with-a-bang/proton-stable-or-unstable/)
- [DUSEL Theory White Paper, arXiv:0810.4551](https://arxiv.org/pdf/0810.4551)
- [Big Bang and Heavy Particles, hep-ph/0411283](https://arxiv.org/pdf/hep-ph/0411283)
