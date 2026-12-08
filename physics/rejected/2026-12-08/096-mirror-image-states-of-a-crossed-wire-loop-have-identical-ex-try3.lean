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

-- @@ Proof
open Classical

lemma ne10 : (1 : Fin 2) ≠ 0 := by decide
lemma ne01 : (0 : Fin 2) ≠ 1 := by decide

lemma fin2_two : ∀ j : Fin 2, j = 0 ∨ j = 1 := by
  first | decide | (intro j; fin_cases j <;> simp)

lemma fin2_three : ∀ j t k : Fin 2, j ≠ t → k = j ∨ k = t := by
  first | decide | (intro j t k h; fin_cases j <;> fin_cases t <;> fin_cases k <;> simp_all)

lemma neA : (({0} : Finset (Fin 2))ᶜ).Nonempty := ⟨1, by first | simp [ne10] | decide⟩
lemma neB : (({1} : Finset (Fin 2))ᶜ).Nonempty := ⟨0, by first | simp [ne01] | decide⟩

lemma cutA0 (x : St 2) : cutMech swMech {0} 0 x = swMech 0 x := by
  unfold cutMech
  simp [neA]

lemma cutA1 (x : St 2) : cutMech swMech {0} 1 x = 1 / 2 := by
  unfold cutMech
  simp only [sum_St2]
  cases hx : x 1 <;> simp [neA, sw1, Fin.forall_fin_two, ne10, ne01, hx] <;> norm_num

lemma cutB1 (x : St 2) : cutMech swMech {1} 1 x = swMech 1 x := by
  unfold cutMech
  simp [neB]

lemma cutB0 (x : St 2) : cutMech swMech {1} 0 x = 1 / 2 := by
  unfold cutMech
  simp only [sum_St2]
  cases hx : x 0 <;> simp [neB, sw0, Fin.forall_fin_two, ne10, ne01, hx] <;> norm_num

lemma CI (a b : Bool) : causeRep swMech ![a, b] ![b, a] = 1 := by
  unfold causeRep
  simp only [sum_St2, tpm2, sw0, sw1]
  cases a <;> cases b <;> first | (norm_num; done) | (simp; done) | (simp; norm_num)

lemma EI (a b : Bool) : effectRep swMech ![a, b] ![b, a] = 1 := by
  unfold effectRep
  simp only [tpm2, sw0, sw1]
  cases a <;> cases b <;> first | (norm_num; done) | (simp; done) | (simp; norm_num)

lemma CA (a b : Bool) : causeRep (cutMech swMech {0}) ![a, b] ![b, a] = 1 / 2 := by
  unfold causeRep
  simp only [sum_St2, tpm2, cutA0, cutA1, sw0]
  cases a <;> cases b <;> first | (norm_num; done) | (simp; done) | (simp; norm_num)

lemma EA (a b : Bool) : effectRep (cutMech swMech {0}) ![a, b] ![b, a] = 1 / 2 := by
  unfold effectRep
  simp only [tpm2, cutA0, cutA1, sw0]
  cases a <;> cases b <;> first | (norm_num; done) | (simp; done) | (simp; norm_num)

lemma CB (a b : Bool) : causeRep (cutMech swMech {1}) ![a, b] ![b, a] = 1 / 2 := by
  unfold causeRep
  simp only [sum_St2, tpm2, cutB0, cutB1, sw1]
  cases a <;> cases b <;> first | (norm_num; done) | (simp; done) | (simp; norm_num)

lemma EB (a b : Bool) : effectRep (cutMech swMech {1}) ![a, b] ![b, a] = 1 / 2 := by
  unfold effectRep
  simp only [tpm2, cutB0, cutB1, sw1]
  cases a <;> cases b <;> first | (norm_num; done) | (simp; done) | (simp; norm_num)

lemma key2 {n : ℕ} (P Q : St n → ℝ) (x : St n) (hP : P x = 1) (hQ : Q x = 1 / 2) :
    Real.log 2 ≤ idiff P Q := by
  have h := idiff_ge P Q x
  rw [hP, hQ] at h
  have e : (1 : ℝ) * Real.log (1 / (1 / 2)) = Real.log 2 := by norm_num
  linarith

lemma phiA (a b : Bool) : Real.log 2 ≤ phiCut (swSys a b) ({0} : Finset (Fin 2)) := by
  unfold phiCut
  exact le_min (key2 _ _ (![b, a] : St 2) (CI a b) (CA a b))
    (key2 _ _ (![b, a] : St 2) (EI a b) (EA a b))

lemma phiB (a b : Bool) : Real.log 2 ≤ phiCut (swSys a b) ({1} : Finset (Fin 2)) := by
  unfold phiCut
  exact le_min (key2 _ _ (![b, a] : St 2) (CI a b) (CB a b))
    (key2 _ _ (![b, a] : St 2) (EI a b) (EB a b))

lemma M_cases (M : Finset (Fin 2)) (h1 : M.Nonempty) (h2 : Mᶜ.Nonempty) :
    M = {0} ∨ M = {1} := by
  obtain ⟨j, hj⟩ := h1
  obtain ⟨t, ht⟩ := h2
  rw [Finset.mem_compl] at ht
  have hjt : j ≠ t := fun h => ht (by rw [← h]; exact hj)
  have hM : M = {j} := by
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro hk
      rcases fin2_three j t k hjt with h | h
      · exact h
      · exact (ht (by rw [← h]; exact hk)).elim
    · intro hk
      rw [hk]; exact hj
  rcases fin2_two j with h | h
  · left; rw [hM, h]
  · right; rw [hM, h]

lemma bigPhi_sw (a b : Bool) : Real.log 2 ≤ bigPhi (swSys a b) := by
  unfold bigPhi
  have hne : Nonempty {M : Finset (Fin (swSys a b).n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ (swSys a b).n = 1)} :=
    ⟨⟨({0} : Finset (Fin 2)), Finset.singleton_nonempty _, Or.inl neA⟩⟩
  refine le_ciInf (fun M => ?_)
  obtain ⟨M, hM1, hM2⟩ := M
  have hM3 : (Mᶜ).Nonempty := by
    rcases hM2 with h | h
    · exact h
    · exact absurd h (by first | decide | simp | norm_num)
  rcases M_cases M hM1 hM3 with h | h
  · subst h; exact phiA a b
  · subst h; exact phiB a b

lemma phi_pos (a b : Bool) : 0 < bigPhi (swSys a b) :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (bigPhi_sw a b)

lemma swMech_swap (i : Fin 2) (x : St 2) :
    swMech (Equiv.swap (0 : Fin 2) 1 i) (x ∘ (Equiv.swap (0 : Fin 2) 1).symm) = swMech i x := by
  rcases fin2_two i with rfl | rfl
  · simp [sw0, sw1, Equiv.swap_apply_left, Equiv.symm_swap, Function.comp]
  · simp [sw0, sw1, Equiv.swap_apply_right, Equiv.symm_swap, Function.comp]

lemma st_swap (a b : Bool) :
    (![b, a] : St 2) = (![a, b] : St 2) ∘ (Equiv.swap (0 : Fin 2) 1).symm := by
  funext k
  rcases fin2_two k with rfl | rfl
  · simp [Equiv.swap_apply_left, Equiv.symm_swap]
  · simp [Equiv.swap_apply_right, Equiv.symm_swap]

lemma iso_sw (a b : Bool) : CausalIso (swSys a b) (swSys b a) :=
  ⟨Equiv.swap (0 : Fin 2) 1, fun i x => swMech_swap i x, st_swap a b⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h i j a b hi hj
  have pi : 0 < bigPhi (w.sys i) := by rw [hi]; exact phi_pos a b
  have pj : 0 < bigPhi (w.sys j) := by rw [hj]; exact phi_pos b a
  obtain ⟨ci, qi, quali⟩ := h i pi
  obtain ⟨cj, qj, _⟩ := h j pj
  have iso : CausalIso (w.sys i) (w.sys j) := by rw [hi, hj]; exact iso_sw a b
  refine ⟨ci, cj, ?_, ?_, (quali j iso).symm⟩
  · rw [qi, hi]; exact bigPhi_sw a b
  · rw [qj, hj]; exact bigPhi_sw b a

/-- Mirror states, both conscious with one bit, but different qualities. -/
def wQ : World where
  sys := fun i => if i = 0 then swSys true false else swSys false true
  conscious := fun _ => True
  quantity := fun _ => Real.log 2
  quality := fun i _ => (i : ℝ)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wQ, fun h => ?_⟩
  have h0 : wQ.sys 0 = swSys true false := by first | rfl | simp [wQ]
  have h1 : wQ.sys 1 = swSys false true := by first | rfl | simp [wQ]
  obtain ⟨_, _, _, _, hq⟩ := h 0 1 true false h0 h1
  have := congrFun hq 0
  norm_num [wQ] at this
