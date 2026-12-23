# The two one-hot states of a two-element swap loop are experientially identical

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [096-the-two-one-hot-states-of-a-two-element-swap-loop-are-experi-try3.lean](096-the-two-one-hot-states-of-a-two-element-swap-loop-are-experi-try3.lean)

## Result
Take the swap loop: two binary elements, where each element's next state is a copy of the other's current state. "Left ON, right OFF" and "left OFF, right ON" are physically different states. They lead to different futures and have different pasts. Even so, IIT as stated forces three things in every world:
- Any system in either of these states is conscious.
- Both have the same quantity of experience.
- Both have exactly the same quality of experience.

So in this system, experience cannot register which of the two units holds the signal.

## How it follows from the hypothesis
1. **Counting states.** A two-element state is a pair of bits, so a sum over all states has four terms (`sum_St2`). Each transition probability is a product of two factors (`tpm2`).
2. **Effect of cutting.** The swap loop has two admissible cuts, sources {0} and sources {1}. Each cut turns exactly one element's mechanism into a fair coin (`cut0_1`, `cut1_0`) and leaves the other element alone (`cut0_0`, `cut1_1`).
3. **Lower bound.** Fix any current state s. The intact cause and effect repertoires put probability 1 on a single state, namely s with its two bits swapped (`swC`, `swE`). Under either cut, that state's probability drops to 1/2 (`swC0`, `swE0`, `swC1`, `swE1`). So each cut loses at least ln 2 on both the cause side and the effect side, and Φ ≥ ln 2 (`bigPhi_sw_ge`).
4. **Upper bound.** On the effect side of cut {0}, every term has the form ab·log(2b) with a, b in [0,1]. Each such term is at most ln 2 (`term_le`). So Φ ≤ ln 2, which gives Φ = ln 2 in every state (`bigPhi_sw`).
5. **Consciousness and quantity.** Φ > 0 in both one-hot states. The hypothesis then makes both systems conscious and sets each quantity equal to its Φ. The two Φ values are equal, so the two quantities are equal.
6. **Quality.** Relabelling the elements with the transposition (0 1) leaves the mechanisms unchanged and turns (ON,OFF) into (OFF,ON). So the two systems are causally isomorphic (`sw_iso`, `tf_swap`). The hypothesis's intrinsic-quality clause then makes their qualities equal.

## Why the hypothesis is needed
Without the hypothesis, the phenomenal fields are unconstrained. In the world `wBad`, system 0 is the swap loop in state (ON,OFF) and system 1 is the swap loop in state (OFF,ON), but no system is conscious. Result fails there. Equal quantity also needs more than the definition of Φ: it needs the hypothesis's claim that quantity equals Φ. Equal quality comes only from the claim that quality is fixed by causal structure up to relabelling.

```lean
/-- A two-element state from the values of element 0 and element 1. -/
def mk2 (a b : Bool) : St 2 := fun k => if k = 0 then a else b

lemma mk2_zero (a b : Bool) : mk2 a b 0 = a := by
  show (if (0 : Fin 2) = 0 then a else b) = a
  exact if_pos rfl

lemma mk2_one (a b : Bool) : mk2 a b 1 = b := by
  show (if (1 : Fin 2) = 0 then a else b) = b
  exact if_neg (by decide)

lemma eta2 (z : St 2) : mk2 (z 0) (z 1) = z := by
  funext k
  revert k
  exact Fin.forall_fin_two.mpr ⟨mk2_zero _ _, mk2_one _ _⟩

lemma sum_St2 (f : St 2 → ℝ) :
    ∑ z : St 2, f z =
      f (mk2 true true) + f (mk2 true false) + (f (mk2 false true) + f (mk2 false false)) := by
  let e : Bool × Bool ≃ St 2 :=
    { toFun := fun p => mk2 p.1 p.2
      invFun := fun z => (z 0, z 1)
      left_inv := fun p => by simp [mk2_zero, mk2_one]
      right_inv := fun z => eta2 z }
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

lemma tpm2 (q : Fin 2 → St 2 → ℝ) (x y : St 2) :
    tpmOf q x y = (if y 0 then q 0 x else 1 - q 0 x) * (if y 1 then q 1 x else 1 - q 1 x) := by
  unfold tpmOf
  rw [Fin.prod_univ_two]

/-- The swap loop: element 0 copies element 1, element 1 copies element 0. -/
def swMech (i : Fin 2) (x : St 2) : ℝ :=
  if i = 0 then (if x 1 then 1 else 0) else (if x 0 then 1 else 0)

lemma sw0 (x : St 2) : swMech 0 x = if x 1 then 1 else 0 := by
  unfold swMech; exact if_pos rfl

lemma sw1 (x : St 2) : swMech 1 x = if x 0 then 1 else 0 := by
  unfold swMech; exact if_neg (by decide)

lemma swMech_nonneg (i : Fin 2) (x : St 2) : 0 ≤ swMech i x := by
  unfold swMech; split_ifs <;> norm_num

lemma swMech_le_one (i : Fin 2) (x : St 2) : swMech i x ≤ 1 := by
  unfold swMech; split_ifs <;> norm_num

lemma sumC (s : St 2) : ∑ a : St 2, tpmOf swMech a s = 1 := by
  rw [sum_St2]
  cases h0 : s 0 <;> cases h1 : s 1 <;>
    norm_num [tpm2, mk2_zero, mk2_one, sw0, sw1, h0, h1]

lemma sw_reach (s : St 2) : 0 < ∑ a : St 2, tpmOf swMech a s := by
  rw [sumC]; norm_num

/-- The swap loop in current state `s`. -/
abbrev swSys (s : St 2) : PhysSystem :=
  { n := 2
    mech := swMech
    mech_nonneg := swMech_nonneg
    mech_le_one := swMech_le_one
    state := s
    reachable := sw_reach s }

/-- The swap loop with only the left unit ON, and the swap loop with only the right unit
ON, are both conscious and have the same quantity and the same quality of experience. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, w.sys i = swSys (mk2 true false) → w.sys j = swSys (mk2 false true) →
    w.conscious i ∧ w.conscious j ∧ w.quantity i = w.quantity j ∧ w.quality i = w.quality j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says three things about the swap loop in the two states (ON,OFF) and (OFF,ON): both are conscious, their quantities are equal, and their qualities are equal. The English claims the same. Calling them "experientially identical" is fair, because conscious, quantity and quality are the only phenomenal fields in the model. The line "experience cannot register which unit holds the signal" is interpretation, but it doesn't claim anything beyond Result. The English also says Φ = ln 2. That is a step in the proof, not part of Result, but it does no harm.
- **From the wild part.** NO. Each conjunct is a direct, one-line use of the hypothesis on one hand-picked system:
  - **Consciousness:** apply the Φ>0 → conscious clause.
  - **Equal quantity:** quantity = Φ, and Φ is the same in both states. Any reasonable Φ must give the same value on causally isomorphic systems, so the exact value ln 2 isn't needed. The work done to prove Φ = ln 2 is incidental.
  - **Equal quality:** the isomorphism clause, used on the transposition (0 1). This one is close to circular. The hypothesis says isomorphic systems have the same quality, and the swap loop is chosen so its two one-hot states are isomorphic by construction.
  
  So the Result is a special case of how the hypothesis was formalised, not something that flows from "consciousness is integrated information". The "physically different states, same experience" framing sounds striking, but it is just what any isomorphism-invariant theory says. A relabelling of units carries no physical meaning in IIT. The real puzzle is the reverse question: whether IIT tells apart functionally equivalent systems with different causal structure. That puzzle is not touched here.
- **Novelty.** KNOWN in substance. IIT identifies experience with the cause-effect structure unfolded from the substrate, so isomorphic structures have the same experience by definition. IIT 4.0 explicitly discusses unit-level symmetries and states that tie. Isomorphic-circuit arguments are the centre of the unfolding-argument debate. I searched for: IIT symmetric states, same experience, isomorphic cause-effect structure, relabeling elements. I found no paper that states the two-node swap-loop example itself, but it is a trivial instance of these known principles.
- **Verdict.** Not worth keeping. The proof is a decorative instantiation of the hypothesis's own invariance clause.

Sources:
- [IIT 4.0 (arXiv 2212.14787)](https://arxiv.org/pdf/2212.14787)
- [System Integrated Information (PMC9955253)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC9955253/)
- [Integrated information theory, Wikipedia](https://en.wikipedia.org/wiki/Integrated_information_theory)
- [Unfolding argument (arXiv 2006.07390)](https://pdf.arxiv.org/pdf/2006.07390)
- [Mathematical Structure of IIT (arXiv 2002.07655)](https://arxiv.org/pdf/2002.07655)
