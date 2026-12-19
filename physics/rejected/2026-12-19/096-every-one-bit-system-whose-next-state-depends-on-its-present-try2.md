# Every one-bit system whose next state depends on its present state is conscious

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [096-every-one-bit-system-whose-next-state-depends-on-its-present-try2.lean](096-every-one-bit-system-whose-next-state-depends-on-its-present-try2.lean)

## Result

Take any world and any system in it that has exactly one binary element. Suppose the element's update probability depends on its own present state, so that P(ON next | ON now) ≠ P(ON next | OFF now). Then that system has experience, and the quantity of that experience is strictly positive. Nothing is assumed about how large the dependence is or which state the system is in now. A bit that is almost pure noise, with p = 0.5001 versus 0.4999, still counts. So does an anti-copying (NOT) bit. Experience is absent only when the dependence is exactly zero.

## How it follows from the hypothesis

1. (`st1_cases`, `tpm1`, `tpmT`, `tpmF`, `causeRep1`) A one-element system has two states, ON and OFF. Its TPM entry for target state y is `p(x)` when y is ON and `1 - p(x)` when y is OFF. Write a = p(ON) and b = p(OFF). The dependence assumption becomes a ≠ b (`phi_pos_one`, which uses the fact that `Fin 1` is a subsingleton).
2. (`cut1`) The only admissible cut severs the self-loop. It replaces the mechanism with the constant m = (a+b)/2. Because a ≠ b and both lie in [0,1], we get 0 < m < 1.
3. (`causeRep_const`) With a constant mechanism, the cut cause repertoire is exactly 1/2 on both prior states. This holds whether the current state is ON or OFF.
4. (`cause_pos`, `half_lt`, `cause_side`) The intact cause repertoire is α/(α+β) and β/(α+β). Here (α,β) = (a,b) if the current state is ON, and (1-a,1-b) if it is OFF. In both cases α ≠ β. So one of the two prior states has probability above 1/2, and its term P·log(P/Q) is strictly positive. The intrinsic difference is a maximum over states, so the cause loss is positive.
5. (`eff_pos`, `effect_side`) Let c be the intact probability of ON next, so c = a or c = b. The cut probability is m. Also c ≠ m, because c+d = 2m with d ≠ c. If c > m, the ON state gives c·log(c/m) > 0. If c < m, the OFF state gives (1-c)·log((1-c)/(1-m)) > 0. So the effect loss is positive.
6. (`phi_pos_lit`, `le_bigPhi`, `phi_pos_one`) φ for the single cut is the minimum of two positive numbers, so it is positive. Every admissible cut is that same cut, so Φ > 0 for every `PhysSystem` with n = 1 that depends on itself.
7. (`main`) The hypothesis applies because Φ > 0. It gives `conscious`, and it gives quantity = Φ > 0.

## Why the hypothesis is needed

The phenomenal fields of a `World` are free. In the world `wNo`, every system is the self-copying bit (a = 1, b = 0, so it depends on itself), and no system is conscious. So `Result` fails there (`needs`). Steps 1 to 6 are pure physics: they show Φ > 0 for the whole family of self-dependent bits. Only the IIT identification turns that into the claim that every such noisy bit has experience, and a positive amount of it.

```lean
/-- The single-element system's mechanism depends on the state at all
(for `n = 1` this means it depends on its own present state). -/
def DependsOnSelf (S : PhysSystem) : Prop :=
  ∃ (k : Fin S.n) (x y : St S.n), S.mech k x ≠ S.mech k y

/-- Every one-bit system whose next state depends, however weakly and noisily,
on its present state has experience of strictly positive quantity. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, (w.sys i).n = 1 → DependsOnSelf (w.sys i) →
    w.conscious i ∧ 0 < w.quantity i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says: for every system with n = 1 whose mechanism takes different values on different states, `conscious i ∧ 0 < quantity i`. The English says the same. "Experience is absent only when the dependence is exactly zero" is just the contrapositive of Result, not an extra converse. The NOT-gate and near-noise examples (0.5001 vs 0.4999) are real instances. One small overreach: the title "is conscious" drops the positive-quantity part, but that makes it weaker, not stronger. So this is a match.
- **From wild: no. The result is a special case of the hypothesis, with a calculation attached.** All the real work is in steps 1–6, which are pure mathematics on the file's own toy Φ. They show that any one-bit mechanism with a ≠ b has Φ > 0 under this definition. Step 7 then plugs that into "Φ > 0 ⇒ conscious, quantity = Φ". That is the hypothesis applied once to a sub-family of systems, with nothing added. The "Why wild" line already says the same thing: "simple circuits are slightly conscious". The parts of the hypothesis that would make it more than a restatement are never touched. The quality / CausalIso clause plays no role, and the quantity clause is only used to get quantity = Φ > 0. Being a special case is one of the listed reasons to answer NO.
- **The Φ > 0 step depends on how the model is built.** It holds because of a convention chosen for n = 1: a single element can be cut from itself, and that cut is treated as admissible. In real IIT, whether a one-element system counts at all depends on how cuts and exclusion are defined. So Φ > 0 for every self-dependent bit comes from that design choice, not from the IIT claim itself. If anything, this weakens the physics content further.
- **Novelty: known.** IIT already says that tiny systems carry minimal integrated information and a minimal amount of experience. Tononi's photodiode example is the textbook case, giving about 1 bit. Critics such as Cerullo attack exactly this conclusion, so the claim that "noisy one-bit feedback systems are minimally conscious" is standard. Moving from the photodiode to an arbitrarily weak dependence (a ≠ b) only spells out what the definitions already give. It is not a new consequence.
- **Searches:** "integrated information theory single element self-loop photodiode minimally conscious phi". Sources:
  - [IEEE Spectrum – A bit of theory: consciousness as integrated information](https://spectrum.ieee.org/a-bit-of-theory-consciousness-as-integrated-information)
  - [Cerullo, "The Problem with Phi" (PMC4574706)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
  - [IEP – Integrated Information Theory](https://iep.utm.edu/int-info)
  - [Wikipedia – Integrated information theory](https://Www.wikipedia.org/wiki/Integrated_Information_Theory)
  - [Philosophy Now – IIT](https://philosophynow.org/issues/121/The_Integrated_Information_Theory_of_Consciousness)
- **Verdict:** not worth keeping. It is a decorative instance of the hypothesis's own "simple circuits are slightly conscious" consequence, and it has long been discussed in the literature.
