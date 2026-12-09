-- @@ Hyp
/-
Hypothesis 96 (Tononi 2004): consciousness is integrated information.

The physics. A system is a finite set of `n` binary elements. Each element `i` has a
stochastic mechanism `mech i x`, which is the probability that `i` is ON at time t+1
given the whole state `x` at time t. Elements update independently given the state.
This gives a transition probability matrix (TPM). The system is in one current state.
That state must be reachable, meaning some prior state can lead to it. Without this,
the cause repertoire is undefined.

Integrated information. This is a simplified system-level version of IIT 4.0.
* A directed cut takes a nonempty set `M` of source elements and a set of targets.
  The targets are the complement of `M`. In a one-element system, the target is the
  element itself, so the cut severs its self-loop. Each target then treats its inputs
  from `M` as uniform noise. This is causal marginalisation.
* The cause repertoire is p(x_{t-1} | s) under a uniform prior. The effect repertoire
  is p(x_{t+1} | s).
* Loss is measured by the intrinsic difference max_x P(x) · log(P(x)/Q(x)). Cutting
  only averages over the actual input among others, so Q(x) > 0 wherever P(x) > 0.
  The `log 0` convention is therefore never hit on states with P(x) > 0.
* For one cut, φ is the minimum of the cause loss and the effect loss. Φ is the
  minimum over all cuts. A system with no elements has no cuts, and its Φ is 0.
The file proves that Φ is positive for a concrete system: one element that copies
itself.

A world is a countable family of physical systems, together with phenomenal facts
about each one: whether it has experience, how much (the quantity), and a point in a
quality space (the quality). These facts are free fields. Only the hypothesis ties
them to Φ.

The claim, as stated: any system with Φ ≠ 0 has experience, with a definite quantity
and quality. "Consciousness IS integrated information" makes the quantity equal to Φ.
It also makes the quality intrinsic to the causal structure, so causally isomorphic
systems (the same up to relabelling elements) have the same quality.
-/

open Classical

/-- Global states of `n` binary elements. -/
abbrev St (n : ℕ) := Fin n → Bool

/-- TPM of mechanisms that act independently given the state: probability of `x → y`. -/
def tpmOf {n : ℕ} (p : Fin n → St n → ℝ) (x y : St n) : ℝ :=
  ∏ i, (if y i then p i x else 1 - p i x)

/-- A physical system: binary elements, their stochastic mechanisms, a current state. -/
structure PhysSystem : Type where
  n : ℕ
  mech : Fin n → St n → ℝ
  mech_nonneg : ∀ i x, 0 ≤ mech i x
  mech_le_one : ∀ i x, mech i x ≤ 1
  state : St n
  reachable : 0 < ∑ a : St n, tpmOf mech a state

/-- Mechanisms after the directed cut with sources `M`. The targets (`Mᶜ`, or `M`
itself when `Mᶜ` is empty) receive noise on their inputs from `M`. -/
def cutMech {n : ℕ} (p : Fin n → St n → ℝ) (M : Finset (Fin n)) (i : Fin n)
    (x : St n) : ℝ :=
  if i ∈ (if Mᶜ.Nonempty then Mᶜ else M) then
    (∑ z : St n, if (∀ k, k ∉ M → z k = x k) then p i z else 0) / (2 : ℝ) ^ M.card
  else p i x

/-- Cause repertoire p(x₀ | s) under a uniform prior. -/
def causeRep {n : ℕ} (p : Fin n → St n → ℝ) (s : St n) (x0 : St n) : ℝ :=
  tpmOf p x0 s / ∑ a, tpmOf p a s

/-- Effect repertoire p(x₂ | s). -/
def effectRep {n : ℕ} (p : Fin n → St n → ℝ) (s : St n) (x2 : St n) : ℝ :=
  tpmOf p s x2

/-- Intrinsic difference between the intact repertoire `P` and the cut one `Q`. -/
def idiff {n : ℕ} (P Q : St n → ℝ) : ℝ :=
  ⨆ x : St n, P x * Real.log (P x / Q x)

/-- Integrated information lost by the directed cut with sources `M`. -/
def phiCut (S : PhysSystem) (M : Finset (Fin S.n)) : ℝ :=
  min (idiff (causeRep S.mech S.state) (causeRep (cutMech S.mech M) S.state))
      (idiff (effectRep S.mech S.state) (effectRep (cutMech S.mech M) S.state))

/-- Integrated information Φ: the minimum loss over all admissible directed cuts. -/
def bigPhi (S : PhysSystem) : ℝ :=
  ⨅ M : {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)},
    phiCut S M.1

/-- Two systems have the same causal structure: they are equal up to relabelling
elements. This covers both the mechanisms and the current state. -/
def CausalIso (S T : PhysSystem) : Prop :=
  ∃ e : Fin S.n ≃ Fin T.n,
    (∀ i x, T.mech (e i) (x ∘ e.symm) = S.mech i x) ∧ T.state = S.state ∘ e.symm

/-- A world: physical systems plus the phenomenal facts about each one.
These facts are not constrained here. -/
structure World : Type where
  sys : ℕ → PhysSystem
  /-- whether system `i` has experience -/
  conscious : ℕ → Prop
  /-- how much experience system `i` has -/
  quantity : ℕ → ℝ
  /-- what the experience of system `i` is like: a point in a quality space -/
  quality : ℕ → (ℕ → ℝ)

/-- IIT: every system with nonzero integrated information has experience. The
quantity of that experience is its Φ. Its quality is fixed by its intrinsic causal
structure, so any causally isomorphic system has the same quality. -/
def Hypothesis (w : World) : Prop :=
  ∀ i : ℕ, 0 < bigPhi (w.sys i) →
    w.conscious i ∧
    w.quantity i = bigPhi (w.sys i) ∧
    (∀ j : ℕ, CausalIso (w.sys i) (w.sys j) → w.quality j = w.quality i)

/-! ### A concrete system with Φ > 0: one element that copies itself -/

def slMech (_i : Fin 1) (x : St 1) : ℝ := if x 0 then 1 else 0

def slState : St 1 := fun _ => true

lemma slMech_nonneg (i : Fin 1) (x : St 1) : 0 ≤ slMech i x := by
  unfold slMech; split_ifs <;> norm_num

lemma slMech_le_one (i : Fin 1) (x : St 1) : slMech i x ≤ 1 := by
  unfold slMech; split_ifs <;> norm_num

lemma univ_St1 :
    (Finset.univ : Finset (St 1)) = {fun _ => true, fun _ => false} := by
  ext z
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases h : z 0
  · right
    exact funext fun k => by rw [Subsingleton.elim k 0]; exact h
  · left
    exact funext fun k => by rw [Subsingleton.elim k 0]; exact h

lemma sum_St1 (f : St 1 → ℝ) :
    ∑ z : St 1, f z = f (fun _ => true) + f (fun _ => false) := by
  have hne : (fun _ => true : St 1) ≠ (fun _ => false) := by
    intro h
    have := congrFun h 0
    simp at this
  rw [univ_St1, Finset.sum_pair hne]

lemma sum_slMech : ∑ z : St 1, slMech 0 z = 1 := by
  rw [sum_St1]; simp [slMech]

lemma tpm_sl (q : Fin 1 → St 1 → ℝ) (x : St 1) : tpmOf q x slState = q 0 x := by
  unfold tpmOf; rw [Fin.prod_univ_one]; simp [slState]

lemma sl_reach : 0 < ∑ a : St 1, tpmOf slMech a slState := by
  simp only [tpm_sl, sum_slMech]
  norm_num

lemma cut_sl (x : St 1) : cutMech slMech Finset.univ 0 x = 1 / 2 := by
  have h1 : ¬ ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty := by simp
  first
  | (simp [cutMech, h1, sum_slMech]; done)
  | (norm_num [cutMech, h1, sum_slMech]; done)
  | (have h2 : (0 : Fin 1) ∈ (if ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty
        then (Finset.univ : Finset (Fin 1))ᶜ else Finset.univ) := by
       rw [if_neg h1]; exact Finset.mem_univ _
     have h3 : ∀ z : St 1,
         (if (∀ k, k ∉ (Finset.univ : Finset (Fin 1)) → z k = x k)
           then slMech 0 z else 0) = slMech 0 z :=
       fun z => if_pos (fun k hk => absurd (Finset.mem_univ k) hk)
     rw [cutMech, if_pos h2, Finset.sum_congr rfl (fun z _ => h3 z), sum_slMech]
     norm_num)

lemma E1 : effectRep slMech slState slState = 1 := by
  unfold effectRep
  rw [tpm_sl]
  simp [slMech, slState]

lemma E2 : effectRep (cutMech slMech Finset.univ) slState slState = 1 / 2 := by
  unfold effectRep
  rw [tpm_sl, cut_sl]

lemma C1 : causeRep slMech slState slState = 1 := by
  unfold causeRep
  simp only [tpm_sl, sum_slMech]
  simp [slMech, slState]

lemma C2 : causeRep (cutMech slMech Finset.univ) slState slState = 1 / 2 := by
  unfold causeRep
  simp only [tpm_sl, cut_sl, sum_St1]
  norm_num

lemma idiff_ge {n : ℕ} (P Q : St n → ℝ) (x : St n) :
    P x * Real.log (P x / Q x) ≤ idiff P Q := by
  unfold idiff
  exact le_ciSup
    (Set.finite_range (fun y : St n => P y * Real.log (P y / Q y))).bddAbove x

/-- One binary element whose next state copies its current state (a self-loop),
currently ON. -/
abbrev selfSys : PhysSystem :=
  { n := 1
    mech := slMech
    mech_nonneg := slMech_nonneg
    mech_le_one := slMech_le_one
    state := slState
    reachable := sl_reach }

lemma phiCut_self : Real.log 2 ≤ phiCut selfSys Finset.univ := by
  have key : ∀ P Q : St 1 → ℝ, P slState = 1 → Q slState = 1 / 2 →
      Real.log 2 ≤ idiff P Q := by
    intro P Q hP hQ
    have h := idiff_ge P Q slState
    rw [hP, hQ] at h
    have e : (1 : ℝ) * Real.log (1 / (1 / 2)) = Real.log 2 := by
      norm_num
    linarith
  unfold phiCut
  exact le_min (key _ _ C1 C2) (key _ _ E1 E2)

lemma bigPhi_self : Real.log 2 ≤ bigPhi selfSys := by
  unfold bigPhi
  have : Nonempty {M : Finset (Fin selfSys.n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ selfSys.n = 1)} :=
    ⟨⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩⟩
  refine le_ciInf (fun M => ?_)
  obtain ⟨M, ⟨j, hj⟩, _⟩ := M
  have hM : M = Finset.univ := by
    ext k
    simp only [Finset.mem_univ, iff_true]
    rw [Subsingleton.elim (α := Fin 1) k j]
    exact hj
  subst hM
  exact phiCut_self

/-- Sanity check: integrated information is not identically zero. -/
theorem selfLoop_phi_pos : 0 < bigPhi selfSys :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) bigPhi_self

/-! ### Witness worlds -/

/-- Every system is the self-loop, which has experience with quantity Φ. -/
def wYes : World where
  sys := fun _ => selfSys
  conscious := fun _ => True
  quantity := fun _ => bigPhi selfSys
  quality := fun _ _ => 0

/-- Every system is the self-loop (Φ > 0), yet none has experience. -/
def wNo : World where
  sys := fun _ => selfSys
  conscious := fun _ => False
  quantity := fun _ => 0
  quality := fun _ _ => 0

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨wYes, ?_⟩
  unfold Hypothesis
  intro i _
  exact ⟨trivial, rfl, fun _ _ => rfl⟩

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨wNo, fun h => ?_⟩
  unfold Hypothesis at h
  exact (h 0 selfLoop_phi_pos).1

-- @@ Stmt
open Classical

/-- The constant global state of a one-element system. -/
def cst (b : Bool) : St 1 := fun _ => b

lemma cst_apply (b : Bool) (i : Fin 1) : cst b i = b := rfl

/-- A deterministic one-bit mechanism: next state is `f` of the current state. -/
def bitMech (f : Bool → Bool) (_i : Fin 1) (x : St 1) : ℝ := if f (x 0) then 1 else 0

lemma bitMech_nonneg (f : Bool → Bool) (i : Fin 1) (x : St 1) : 0 ≤ bitMech f i x := by
  unfold bitMech; split_ifs <;> norm_num

lemma bitMech_le_one (f : Bool → Bool) (i : Fin 1) (x : St 1) : bitMech f i x ≤ 1 := by
  unfold bitMech; split_ifs <;> norm_num

lemma tpm_const (q : Fin 1 → St 1 → ℝ) (x : St 1) (b : Bool) :
    tpmOf q x (cst b) = if b then q 0 x else 1 - q 0 x := by
  unfold tpmOf
  rw [Fin.prod_univ_one] <;> rfl

lemma den (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) :
    ∑ a : St 1, tpmOf (bitMech f) a (cst b) = 1 := by
  rw [sum_St1]
  simp only [tpm_const, bitMech]
  cases b <;> cases h1 : f true <;> cases h2 : f false <;> simp_all

lemma bit_reach (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) :
    0 < ∑ a : St 1, tpmOf (bitMech f) a (cst b) := by
  rw [den f hf b]; norm_num

/-- A one-bit feedback unit: a latch (`f = id`) or an inverter (`f = not`), in state `b`. -/
abbrev bitSys (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) : PhysSystem :=
  { n := 1
    mech := bitMech f
    mech_nonneg := bitMech_nonneg f
    mech_le_one := bitMech_le_one f
    state := cst b
    reachable := bit_reach f hf b }

/-- Every deterministic one-bit feedback unit in the world is conscious, with at least
log 2 nats (one bit) of experience. -/
def Result (w : World) : Prop :=
  ∀ (i : ℕ) (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool),
    w.sys i = bitSys f hf b → w.conscious i ∧ Real.log 2 ≤ w.quantity i

-- @@ Proof
open Classical

lemma sum_bit (f : Bool → Bool) (hf : f true ≠ f false) :
    ∑ z : St 1, bitMech f 0 z = 1 := by
  rw [sum_St1]
  simp only [bitMech]
  cases h1 : f true <;> cases h2 : f false <;> simp_all

lemma cut_bit (f : Bool → Bool) (hf : f true ≠ f false) (x : St 1) :
    cutMech (bitMech f) Finset.univ 0 x = 1 / 2 := by
  have h1 : ¬ ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty := by simp
  first
  | (simp [cutMech, sum_bit f hf]; done)
  | (simp [cutMech, h1, sum_bit f hf]; done)
  | (norm_num [cutMech, h1, sum_bit f hf]; done)
  | (have h2 : (0 : Fin 1) ∈ (if ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty
        then (Finset.univ : Finset (Fin 1))ᶜ else Finset.univ) := by
       rw [if_neg h1]; exact Finset.mem_univ _
     have h3 : ∀ z : St 1,
         (if (∀ k, k ∉ (Finset.univ : Finset (Fin 1)) → z k = x k)
           then bitMech f 0 z else 0) = bitMech f 0 z :=
       fun z => if_pos (fun k hk => absurd (Finset.mem_univ k) hk)
     rw [cutMech, if_pos h2, Finset.sum_congr rfl (fun z _ => h3 z), sum_bit f hf]
     norm_num)

lemma pre_exists (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) :
    ∃ c, f c = b := by
  by_cases h : f true = b
  · exact ⟨true, h⟩
  · refine ⟨false, ?_⟩
    cases b <;> cases h1 : f true <;> cases h2 : f false <;> simp_all

lemma E1b (f : Bool → Bool) (b : Bool) :
    effectRep (bitMech f) (cst b) (cst (f b)) = 1 := by
  unfold effectRep
  rw [tpm_const]
  simp only [bitMech, cst_apply]
  first
  | (rcases Bool.eq_false_or_eq_true (f b) with h | h <;> simp [h]; done)
  | (cases h : f b <;> simp; done)
  | (split_ifs <;> simp_all)

lemma E2b (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) :
    effectRep (cutMech (bitMech f) Finset.univ) (cst b) (cst (f b)) = 1 / 2 := by
  simp only [effectRep, tpm_const, cut_bit f hf]
  first
  | (split_ifs <;> norm_num; done)
  | (cases h : f b <;> norm_num)

lemma num (f : Bool → Bool) (c b : Bool) (hc : f c = b) :
    tpmOf (bitMech f) (cst c) (cst b) = 1 := by
  simp only [tpm_const, bitMech, cst_apply, hc]
  first
  | (cases b <;> simp; done)
  | (split_ifs <;> norm_num)

lemma C1b (f : Bool → Bool) (hf : f true ≠ f false) (c b : Bool) (hc : f c = b) :
    causeRep (bitMech f) (cst b) (cst c) = 1 := by
  simp only [causeRep, num f c b hc, den f hf b, div_one]

lemma C2b (f : Bool → Bool) (hf : f true ≠ f false) (c b : Bool) :
    causeRep (cutMech (bitMech f) Finset.univ) (cst b) (cst c) = 1 / 2 := by
  simp only [causeRep, tpm_const, cut_bit f hf, sum_St1]
  cases b <;> norm_num

lemma key (P Q : St 1 → ℝ) (x : St 1) (hP : P x = 1) (hQ : Q x = 1 / 2) :
    Real.log 2 ≤ idiff P Q := by
  have h := idiff_ge P Q x
  rw [hP, hQ] at h
  have e : (1 : ℝ) * Real.log (1 / (1 / 2)) = Real.log 2 := by
    norm_num
  linarith

lemma phiCut_bit (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) :
    Real.log 2 ≤ phiCut (bitSys f hf b) Finset.univ := by
  obtain ⟨c, hc⟩ := pre_exists f hf b
  unfold phiCut
  exact le_min (key _ _ _ (C1b f hf c b hc) (C2b f hf c b))
    (key _ _ _ (E1b f b) (E2b f hf b))

lemma bigPhi_bit (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) :
    Real.log 2 ≤ bigPhi (bitSys f hf b) := by
  unfold bigPhi
  have : Nonempty {M : Finset (Fin (bitSys f hf b).n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ (bitSys f hf b).n = 1)} :=
    ⟨⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩⟩
  refine le_ciInf (fun M => ?_)
  obtain ⟨M, ⟨j, hj⟩, _⟩ := M
  have hM : M = Finset.univ := by
    ext k
    simp only [Finset.mem_univ, iff_true]
    rw [Subsingleton.elim (α := Fin 1) k j]
    exact hj
  subst hM
  exact phiCut_bit f hf b

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw i f hf b hi
  have hΦ : Real.log 2 ≤ bigPhi (w.sys i) := by
    rw [hi]; exact bigPhi_bit f hf b
  have hpos : 0 < bigPhi (w.sys i) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) hΦ
  obtain ⟨hc, hq, _⟩ := hw i hpos
  refine ⟨hc, ?_⟩
  rw [hq]
  exact hΦ

/-- Every system is a latch in state ON, yet nothing has experience. -/
def wOff : World where
  sys := fun _ => bitSys id (by decide) true
  conscious := fun _ => False
  quantity := fun _ => 0
  quality := fun _ _ => 0

theorem needs : ∃ w, ¬ Result w :=
  ⟨wOff, fun h => (h 0 id (by decide) true rfl).1⟩
