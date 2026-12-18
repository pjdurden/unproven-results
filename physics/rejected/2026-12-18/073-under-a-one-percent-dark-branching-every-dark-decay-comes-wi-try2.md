# Under a one percent dark branching, every dark decay comes with between 66 and 199 proton-emitting decays

- Hypothesis: #73 Neutrons decay into the dark ([file](../../hypotheses/073-neutrons-decay-into-the-dark.md), [Lean](../../formal/H073.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [073-under-a-one-percent-dark-branching-every-dark-decay-comes-wi-try2.lean](073-under-a-one-percent-dark-branching-every-dark-decay-comes-wi-try2.lean)

## Result
Assume the conservation laws and kinematics built into `World`: energy, charge, spin and visible baryon number are conserved, and the proton is the only visible baryon lighter than the neutron. Then a dark branching that rounds to one percent fixes the ratio of the proton-emitting decay rate Γ_p to the dark decay rate Γ_dark:

 Γ_dark > 0 and (197/3)·Γ_dark < Γ_p ≤ 199·Γ_dark.

So for each dark decay there are more than 65.67 and at most 199 decays that emit a proton. The converse also holds: this window on Γ_p/Γ_dark implies the dark branching rounds to one percent. The two conditions are therefore equivalent.

This needs more than "Γ_p ≤ Γ_total − Γ_dark". With that alone, Γ_p could be arbitrarily small, because a hidden visible channel with no proton could take up the rest of the rate. The proof shows that no such channel can exist.

## How it follows from the hypothesis
1. **Kinematics forces each product to be light.** Masses are nonnegative. So every particle in an open channel weighs no more than the channel's total mass, and that total is below m_n (`le_sum_of_mem'`).
2. **Every all-visible open channel contains a proton.** Visible baryon number is conserved, so the channel's baryon numbers sum to 1. Some product must therefore have positive baryon number (`exists_pos_of_sum_pos`). By step 1 that product is lighter than the neutron, and the only visible baryon lighter than the neutron is the proton (`visible_has_proton`).
3. **Every channel falls in exactly one class.** Each open channel either emits a proton or is a dark decay, never both. So for every final state s, rate(s) = 1_dark(s)·rate(s) + 1_p(s)·rate(s) (`rate_split`).
4. **The rates add up.** Both indicator series are summable, since each is squeezed between 0 and the rate. Summing the identity from step 3 gives Γ_total = Γ_dark + Γ_p (`total_split`).
5. **The branching becomes the ratio window.** The hypothesis gives B ≥ 1/200, so Γ_total ≠ 0, and Γ_total > 0 because both parts are nonnegative. Then Γ_dark = B·Γ_total. Multiplying 1/200 ≤ B < 3/200 by Γ_total and using step 4 gives Γ_dark > 0, Γ_p ≤ 199·Γ_dark and Γ_p > (197/3)·Γ_dark (`main`).
6. **The converse.** Reversing the inequalities, again through step 4, takes the ratio window back to 1/200 ≤ B < 3/200 (`reverse`).

## Why the hypothesis is needed
The result uses both ends of the one percent window. The lower edge B ≥ 1/200 gives exactly Γ_p ≤ 199·Γ_dark, and the upper edge B < 3/200 gives exactly Γ_p > (197/3)·Γ_dark. A different branching moves the window: for example, B = 0.1 gives Γ_p = 9·Γ_dark, which fails the result. Since the result is equivalent to the hypothesis, any world that violates the hypothesis also violates the result. One example is the sample world with no dark decay, where Γ_dark = 0.

```lean
/-- Each dark decay is accompanied by more than 197/3 and at most 199 proton-emitting
decays: the dark rate is positive and the proton rate lies in that window relative to it. -/
def Result (w : World) : Prop :=
  0 < w.darkRate ∧ 197 / 3 * w.darkRate < w.protonRate ∧ w.protonRate ≤ 199 * w.darkRate
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English overstates the Lean `Result` in three places.
  - The title says "between 66 and 199". `Result` only gives Γ_p/Γ_dark > 197/3 ≈ 65.67, so a ratio of 65.8 satisfies `Result` but fails the "66" claim.
  - The English claims a converse and says the two conditions are equivalent (`reverse`). `Result` states only one direction, so that claim is outside it.
  - The English says the proof "shows that no such channel can exist" (a hidden visible channel with no proton). That is a lemma inside the proof, not part of `Result`.
- **From wild.** `Result` does not depend on the dark-decay idea itself.
  - **Where the work is done:** Γ_total = Γ_dark + Γ_p comes from the assumptions built into `World`: energy, charge and baryon conservation, nonnegative masses, the proton being the only light visible baryon, and the dark/proton split.
  - **What the hypothesis adds:** it only supplies the number 1/200 ≤ B < 3/200. The rest is algebra: B = Γ_d/(Γ_d+Γ_p) becomes Γ_p/Γ_d ∈ (197/3, 199].
  - **It is a restatement:** the claim itself says it is equivalent to the hypothesis. Nothing new about the physics follows, and any branching value would give its own window the same way. (The ≈1% branching is part of the hypothesis itself, not a consequence of it.)
- **Novelty.** The literature already has this relation, τ_bottle = τ_beam × Br(n → p + anything), with a ≈1% dark branch explaining the beam–bottle gap. That is the content here, written as a rate ratio. The 2023 review also says nuclear dark-decay limits rule out generic dark channels at 1%, which makes the physics case even weaker.
- **Search:** one query, "Fornal Grinstein neutron dark decay branching 1% beam bottle lifetime proton rate".

Verdict: not worth keeping. It is a tautology of the model plus the hypothesis, and the English oversells it.

Sources:
- [Fornal & Grinstein, Neutron Lifetime Discrepancy as a Sign of a Dark Sector? (arXiv:1810.00862)](https://arxiv.org/pdf/1810.00862)
- [Dark Side of the Neutron? (arXiv:1811.03086)](https://arxiv.org/pdf/1811.03086)
- [Neutron Dark Decay review (arXiv:2306.11349)](https://arxiv.org/pdf/2306.11349)
- [On the possibility to observe neutron dark decay in nuclei (arXiv:1803.01334)](https://arxiv.org/pdf/1803.01334)
