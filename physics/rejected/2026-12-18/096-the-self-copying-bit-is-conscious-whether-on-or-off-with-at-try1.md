# The self-copying bit is conscious whether ON or OFF, with at least log 2 of experience either way

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [096-the-self-copying-bit-is-conscious-whether-on-or-off-with-at-try1.lean](096-the-self-copying-bit-is-conscious-whether-on-or-off-with-at-try1.lean)

## Result
Take any world and look at any system in it that is a single binary element copying its own state to the next time step. If that element is currently ON or currently OFF, the system has experience, and the amount is at least log 2 (one bit, measured in nats). Every ON copy of this element also has exactly the same experienced quality as every other ON copy.

The file only shows that the ON state has Φ > 0. The OFF case is new. A self-copying element that is resting OFF has the same causal power as one that is ON, so under IIT it is just as conscious. In this model, then, experience does not need any activity. A silent memory bit has it.

## How it follows from the hypothesis
1. `tpm_off`: with the current state OFF, the probability of each transition is `1 - mech 0 x`.
2. `off_reach`: the OFF state can be reached (from the OFF prior state), so the OFF system `offSys` is a valid physical system.
3. `E1off`, `E2off`: the intact effect repertoire gives the OFF state probability 1. After the only admissible cut (severing the self-loop) the mechanism becomes `1/2` (`cut_sl`), so the probability drops to `1/2`.
4. `C1off`, `C2off`: the same holds for the cause repertoire. The intact value is 1 and the cut value is `(1/2)/(1/2+1/2) = 1/2`.
5. `phiCut_off`, `bigPhi_off`: the intrinsic difference is at least `1 · log(1/(1/2)) = log 2` for both cause and effect. The only admissible cut is the full set, so `log 2 ≤ Φ(offSys)` and therefore `Φ > 0`.
6. `iso_self`: the identity relabelling makes the ON self-loop causally isomorphic to itself.
7. `main`: if a system is the ON or OFF self-loop, then `Φ > 0` (from the file's `bigPhi_self` or from step 5). The hypothesis then gives experience and sets quantity equal to Φ, which is at least log 2. For two ON copies, step 6 together with the quality clause makes their qualities equal.

## Why the hypothesis is needed
In a World, consciousness, quantity and quality are free fields. The world `wNo` contains only ON self-loops, and none of them has experience, so the Result fails there (`needs`). The only thing that connects Φ to the phenomenal facts is the hypothesis.

```lean
def offState : St 1 := fun _ => false

lemma tpm_off (q : Fin 1 → St 1 → ℝ) (x : St 1) :
    tpmOf q x offState = 1 - q 0 x := by
  unfold tpmOf; rw [Fin.prod_univ_one]; simp [offState]

lemma off_reach : 0 < ∑ a : St 1, tpmOf slMech a offState := by
  simp only [tpm_off, sum_St1]
  norm_num [slMech]

/-- One binary element that copies itself, currently OFF. -/
abbrev offSys : PhysSystem :=
  { n := 1
    mech := slMech
    mech_nonneg := slMech_nonneg
    mech_le_one := slMech_le_one
    state := offState
    reachable := off_reach }

def Result (w : World) : Prop :=
  (∀ i : ℕ, (w.sys i = selfSys ∨ w.sys i = offSys) →
      w.conscious i ∧ Real.log 2 ≤ w.quantity i) ∧
  (∀ i j : ℕ, w.sys i = selfSys → w.sys j = selfSys →
      w.quality i = w.quality j)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English describes the Result correctly. Both the ON and the OFF copies of the system with mechanism `slMech` are conscious, and each has quantity ≥ log 2 (log 2 nats is one bit). All ON copies have the same quality. "Any single binary element copying its own state" is the same as `w.sys i = selfSys ∨ offSys`, because the deterministic copy mechanism is exactly `slMech` and the proof fields are irrelevant. The extra commentary ("experience does not need any activity", "a silent memory bit has it") is interpretation, not a stronger formal claim.
- **FROM_WILD.** The Result just applies the Hypothesis to two specific systems.
  - The only real work is computing Φ(offSys) ≥ log 2 for a one-element model. That is plain arithmetic inside the modelling assumptions (cut_sl gives 1/2, and the intrinsic difference is 1·log 2). It mirrors the file's own ON computation with the state flipped.
  - The Hypothesis is used only as modus ponens on `0 < Φ`.
  - The quality clause is trivial. Both systems are literally `selfSys`, so the identity relabelling gives CausalIso. Nothing about IIT's wild content (that experience *is* causal structure) does any work beyond restating "Φ>0 ⇒ conscious, quantity = Φ".
  - The OFF/ON symmetry comes from the model, not the hypothesis. A deterministic copy gate is symmetric under swapping ON and OFF, so the same Φ is inevitable.
  - This is a special case of the hypothesis, not a consequence of it.
- **NOVELTY.** IIT's own literature already says that inactive elements, or even a fully silent system, can support experience:
  - IIT 3.0 says a complex can generate a maximally irreducible cause-effect structure even when its elements are inactive.
  - IIT 4.0 distinguishes inactive units (which still contribute) from inactivated ones (which do not).
  - Bartlett (2022) spells out the predictions that a "silent brain" can be conscious and that disabling neurons which are already inactive changes experience.
  - Aaronson made the inactive-gate-grid objection, and Tononi reportedly accepted it.

  "A silent bit is as conscious as an active one" is therefore a known and much-discussed implication, not a new result.
- **Verdict:** not worth keeping. It is a trivial instantiation of the hypothesis plus a toy computation, and the conclusion is already in the literature.

Sources:
- [Bartlett 2022, PMC9574698](https://pmc.ncbi.nlm.nih.gov/articles/PMC9574698)
- [IIT 3.0, PMC4014402](https://pmc.ncbi.nlm.nih.gov/articles/PMC4014402)
- [IIT 4.0, arXiv 2212.14787](https://arxiv.org/pdf/2212.14787)
- [Wikipedia: Integrated information theory](https://Www.wikipedia.org/wiki/Integrated_Information_Theory)
