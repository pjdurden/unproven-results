# Proton-emitting decays outnumber dark decays by a factor between 197/3 and 199

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [073-proton-emitting-decays-outnumber-dark-decays-by-a-factor-bet-try2.lean](073-proton-emitting-decays-outnumber-dark-decays-by-a-factor-bet-try2.lean)

## Result

In every World where the hypothesis holds, the total rate of decays that emit a proton (the rate a beam experiment counts) is between 197/3 (about 65.7) and 199 times the total dark-decay rate:

  protonRate ≤ 199 · darkRate  and  197 · darkRate < 3 · protonRate.

The converse also holds, so this is equivalent to the hypothesis. The part that has to be derived is an exact sum rule, protonRate + darkRate = totalRate. It is not built into the definitions. It holds because every allowed decay either emits a proton or is a dark decay. This comes from combining baryon number conservation, energy conservation, nonnegative masses and the fact that the proton is the only light visible baryon. Without the sum rule, the 1% figure only fixes dark decays against the total rate. It says nothing about how dark decays compare with the proton-emitting rate.

## How it follows from the hypothesis

1. **Mass bound.** Masses are nonnegative, so each particle in a final state has mass at most the summed mass of that state (`mem_le_sum`, using `sum_nonneg'`).
2. **Every visible channel emits a proton.** Take a channel with positive rate, no proton and no dark particle. Baryon conservation makes its baryon sum equal to 1. So some product has positive baryon number (`exists_pos_of_sum`). By step 1 and energy conservation, that product is lighter than the neutron. `light_baryon` then says it is the proton, which is a contradiction. So a channel with positive rate and no proton is a dark decay (`dark_of_noProton`).
3. **Each channel's rate splits exactly.** For every final state s, rate s = (proton indicator) + (dark indicator). If s contains a proton, it is not a dark decay by definition. If it has no proton, step 2 makes it a dark decay, or else its rate is zero (`rate_split`).
4. **Sum rule.** Both indicator series are summable, and adding their sums gives totalRate = protonRate + darkRate (`total_split`).
5. **Positive total rate and the branching identity.** Beta decay has positive rate, so totalRate > 0 (`total_pos`). Therefore darkRate = darkBranching · totalRate (`branch_mul`).
6. **The bounds.** Multiply 1/200 ≤ B < 3/200 by T > 0 and substitute T = P + D. This gives P ≤ 199·D and 197·D < 3·P (`main`).
7. **Converse.** Reversing step 6 recovers 1/200 ≤ B < 3/200 (`reverse`).

## Why the hypothesis is needed

Take the sample world with dark branching 0. Its dark rate is 0 and its proton rate equals the total rate, which is positive. So `protonRate ≤ 199 · darkRate` fails (`needs`).

The numbers themselves also matter, not just whether a dark channel is open. Since `reverse` shows Result is equivalent to the hypothesis, any dark branching outside [1/200, 3/200) breaks Result. For example, a branching of 1/1000 gives a ratio of 999, and a branching of 1/10 gives a ratio of 9.

```lean
/-- The rate of proton-emitting decays is between 197/3 and 199 times the dark decay rate. -/
def Result (w : World) : Prop :=
  w.protonRate ≤ 199 * w.darkRate ∧ 197 * w.darkRate < 3 * w.protonRate
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Verdict: not worth keeping.** The Result just restates the hypothesis algebraically, and the relation it encodes is the starting point of the Fornal–Grinstein paper.

- **MATCH.** Result says P ≤ 199·D and 197·D < 3·P, so P/D lies in (197/3, 199]. The English "outnumber by a factor between 197/3 and 199" says the same thing, give or take which endpoints count. It doesn't overclaim.
- **FROM_WILD.**
  - The only real work is the sum rule protonRate + darkRate = totalRate. It comes entirely from the modelling axioms: `baryon_cons`, `energy_cons`, `mass_nonneg` and `light_baryon`. The model was built so that any decay without a proton has to be a dark decay. The wild claim (a dark branching of about 1%) plays no part in it.
  - Once the sum rule is in place, Result is the hypothesis bound 1/200 ≤ B < 3/200 multiplied by T and rewritten as a P:D ratio. The writeup admits this itself: `reverse` proves Result is *equivalent* to the hypothesis. That makes it a restatement, so the answer is NO.
- **NOVELTY.**
  - The relation τ_beam = τ_n / Br(n → p + anything) is the textbook link between beam and bottle lifetimes. With Br(n → p + anything) = 1 − Br_dark ≈ 0.99, it is exactly the observation that motivated Fornal–Grinstein (878.4 s / 0.99 ≈ 887 s against a beam average of about 888 s).
  - Turning P/(P+D) ≈ 0.99 into P/D ≈ 99 (with rounding margins) adds nothing new.
  - On the physics: a dark branch big enough to explain the gap has since been excluded at more than 4σ for the n → χγ channel, and nuclear dark-decay searches have ruled out a 1% branch more generally.
- **Search:** "Fornal Grinstein neutron dark decay beam bottle lifetime branching ratio 1%" (standard mode).

Sources:
- [arXiv:1801.01124 (Fornal & Grinstein)](https://arxiv.org/pdf/1801.01124.pdf)
- [arXiv:2306.11349 (Fornal review, Neutron Dark Decay)](https://arxiv.org/pdf/2306.11349)
- [arXiv:1802.01595 (search for n → X + γ)](https://arxiv.org/pdf/1802.01595)
- [arXiv:1811.03086 (Dark Side of the Neutron?)](https://arxiv.org/pdf/1811.03086)
- [arXiv:2203.02758 (neutron decay in neutron stars)](https://arxiv.org/pdf/2203.02758)
