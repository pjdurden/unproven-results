# Mirror-image states of a crossed-wire loop have identical experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [096-mirror-image-states-of-a-crossed-wire-loop-have-identical-ex-try3.lean](096-mirror-image-states-of-a-crossed-wire-loop-have-identical-ex-try3.lean)

## Result
Take a two-element loop in which each binary element copies the *other* element's previous state: a pair of crossed wires. In any world where IIT holds, put one copy of this loop in state (a, b) and another copy in the mirrored state (b, a). Then:

1. both copies have experience;
2. each has at least one bit of it (quantity ≥ log 2 nats);
3. the two experiences have exactly the same quality.

This holds even when a ≠ b, so the two copies are in physically different states: in one the first wire is ON, in the other the second wire is. So IIT predicts that experience cannot register *which* of two symmetric wires carries the ON signal.

## How it follows from the hypothesis
1. `sum_St2`, `tpm2`: sums over the four states of two bits and the two-factor TPM are written out explicitly.
2. `cutA0`, `cutA1`, `cutB0`, `cutB1`. The loop has two admissible cuts, M = {0} and M = {1}. Under each cut, the target element's only input is noised, so it turns ON with probability 1/2. The source element keeps its intact mechanism.
3. `CI`, `CA`, `EI`, `EA`, `CB`, `EB`. In state (a, b), the actual prior state and the actual next state are both (b, a):
   - With the loop intact, both the cause and the effect repertoire give that state probability 1.
   - After either cut, each repertoire gives it probability 1/2.
4. `key2`, `phiA`, `phiB`. Each repertoire therefore loses at least 1·log(1/(1/2)) = log 2. `M_cases` shows these two cuts are the only admissible ones, so `bigPhi_sw` gives Φ ≥ log 2 in every state, and `phi_pos` gives Φ > 0.
5. `swMech_swap`, `st_swap`, `iso_sw`. Swapping the two element labels leaves the mechanism unchanged and turns state (a, b) into (b, a). So the two loops are causally isomorphic.
6. `main`. Φ > 0 for both copies, so the hypothesis gives each one experience with quantity equal to Φ, which is at least log 2. Its causal-structure clause, applied to the isomorphism from step 5, forces the two qualities to be equal.

## Why the hypothesis is needed
Without the hypothesis, the phenomenal fields are free. In the world `wQ`, one loop is in state (ON, OFF) and another in (OFF, ON). Both are conscious and both have quantity log 2, but their qualities differ, so `Result` fails. Physics alone does not stop mirror states from differing in quality. The equality comes only from IIT's claim that quality is fixed by intrinsic causal structure, together with the non-obvious fact that the two different states are related by a causal isomorphism of a system whose Φ is positive.

```lean
open Classical

/-- Crossed-wire loop: element `i` copies the other element's previous state. -/
def swMech (i : Fin 2) (x : St 2) : ℝ := if x i.rev then 1 else 0

lemma rev0 : (0 : Fin 2).rev = 1 := by first | rfl | decide
lemma rev1 : (1 : Fin 2).rev = 0 := by first | rfl | decide

lemma sw0 (x : St 2) : swMech 0 x = if x 1 then 1 else 0 := by
  first
  | (unfold swMech; rw [rev0])
  | simp [swMech, rev0]

lemma sw1 (x : St 2) : swMech 1 x = if x 0 then 1 else 0 := by
  first
  | (unfold swMech; rw [rev1])
  | simp [swMech, rev1]

lemma swMech_nonneg (i : Fin 2) (x : St 2) : 0 ≤ swMech i x := by
  unfold swMech; split_ifs <;> norm_num

lemma swMech_le_one (i : Fin 2) (x : St 2) : swMech i x ≤ 1 := by
  unfold swMech; split_ifs <;> norm_num

lemma sum_St2 (f : St 2 → ℝ) :
    ∑ z : St 2, f z
      = f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp f, Fintype.sum_prod_type]
  first
  | (simp only [Fintype.sum_bool, finTwoArrowEquiv_symm_apply]; ring)
  | (simp [Fintype.sum_bool]; ring)
  | simp [Fintype.sum_bool, add_assoc]

lemma tpm2 (q : Fin 2 → St 2 → ℝ) (x y : St 2) :
    tpmOf q x y = (if y 0 then q 0 x else 1 - q 0 x) * (if y 1 then q 1 x else 1 - q 1 x) := by
  unfold tpmOf; rw [Fin.prod_univ_two]

lemma sw_reach (a b : Bool) : 0 < ∑ x : St 2, tpmOf swMech x ![a, b] := by
  simp only [sum_St2, tpm2, sw0, sw1]
  cases a <;> cases b <;> first | (norm_num; done) | (simp; done) | (simp; norm_num)

/-- The crossed-wire loop in state `(a, b)`. -/
abbrev swSys (a b : Bool) : PhysSystem :=
  { n := 2
    mech := swMech
    mech_nonneg := swMech_nonneg
    mech_le_one := swMech_le_one
    state := ![a, b]
    reachable := sw_reach a b }

/-- Any copy of the crossed-wire loop in state `(a,b)` and any copy in the mirrored
state `(b,a)` both have experience, each of at least one bit, and their experiences
have exactly the same quality. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, ∀ a b : Bool, w.sys i = swSys a b → w.sys j = swSys b a →
    w.conscious i ∧ w.conscious j ∧
    Real.log 2 ≤ w.quantity i ∧ Real.log 2 ≤ w.quantity j ∧
    w.quality i = w.quality j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** The English matches `Result`. Both say that copies in states (a,b) and (b,a) are conscious, that each quantity is at least log 2 nats (one bit), and that the two qualities are equal. The closing line, "experience cannot register *which* wire carries the ON signal", goes a little beyond `Result`, but it is commentary, not part of the claim.
- **From the wild part: NO.** This is a special case of the hypothesis with nothing new added:
  - **Consciousness and quantity:** these come from plugging one hand-computed system with Φ>0 into the hypothesis's universal clause. The only new work is a Φ calculation in the authors' own simplified IIT. That is a fact about the model, not a consequence of the wild claim. It is the same exercise as the self-loop sanity check already in the hypothesis file.
  - **Quality equality:** this is just the hypothesis's `CausalIso → equal quality` clause, applied to the label swap 0↔1. The "non-obvious fact" the English stresses is that swapping labels turns (a,b) into (b,a) while leaving the crossed-wire mechanism unchanged. That is a trivial symmetry. `CausalIso` was written to include the state, so it was built to make results like this immediate.
  - **The "physically different states" framing:** the two states differ only by how the elements are labelled. Invariance under relabelling is exactly what was put into the model. So the striking-sounding conclusion is a feature of the definitions, not a prediction that follows from the wild claim.
  - **The `wQ` counter-world** only shows that the hypothesis is used at all. It does not show that it is used in a non-trivial way.
- **Novelty: KNOWN.** IIT 3.0/4.0 already says the quality of an experience is the cause-effect (Φ-)structure, so systems with isomorphic structures have the same experience. Small COPY/loop systems with Φ>0 are standard teaching examples. I found no paper on this exact mirror-state case, but it is an immediate consequence of the stated identity, not a new result.
  - Search run: "integrated information theory isomorphic cause-effect structure same experience symmetric two-node COPY loop"
  - IIT 4.0 (Albantakis et al.): https://arxiv.org/pdf/2212.14787
  - System integrated information: https://arxiv.org/pdf/2212.14537
  - Wikipedia: https://en.wikipedia.org/wiki/Integrated_information_theory
  - Related discussion: https://arxiv.org/pdf/2604.11482 ; https://pmc.ncbi.nlm.nih.gov/articles/10581496
- **Verdict:** don't keep it. It is a routine special case.
