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

-- @@ Proof
lemma compl0 : ({0} : Finset (Fin 2))ᶜ = {1} := by
  first
  | decide
  | (ext k; fin_cases k <;> simp)

lemma compl1 : ({1} : Finset (Fin 2))ᶜ = {0} := by
  first
  | decide
  | (ext k; fin_cases k <;> simp)

lemma cond0 (z x : St 2) :
    (∀ k, k ∉ ({0} : Finset (Fin 2)) → z k = x k) ↔ z 1 = x 1 := by
  constructor
  · intro h
    exact h 1 (by decide)
  · intro h k hk
    have hk1 : k = 1 := by
      revert hk
      revert k
      decide
    rw [hk1]
    exact h

lemma cond1 (z x : St 2) :
    (∀ k, k ∉ ({1} : Finset (Fin 2)) → z k = x k) ↔ z 0 = x 0 := by
  constructor
  · intro h
    exact h 0 (by decide)
  · intro h k hk
    have hk0 : k = 0 := by
      revert hk
      revert k
      decide
    rw [hk0]
    exact h

lemma cut0_0 (x : St 2) : cutMech swMech {0} 0 x = swMech 0 x := by
  unfold cutMech
  rw [compl0, if_pos (Finset.singleton_nonempty (1 : Fin 2)),
    if_neg (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide)]

lemma cut0_1 (x : St 2) : cutMech swMech {0} 1 x = 1 / 2 := by
  unfold cutMech
  rw [compl0, if_pos (Finset.singleton_nonempty (1 : Fin 2)),
    if_pos (Finset.mem_singleton_self (1 : Fin 2)), Finset.card_singleton, pow_one]
  simp only [cond0]
  rw [sum_St2]
  cases h : x 1 <;> simp [mk2_zero, mk2_one, sw1, h]

lemma cut1_1 (x : St 2) : cutMech swMech {1} 1 x = swMech 1 x := by
  unfold cutMech
  rw [compl1, if_pos (Finset.singleton_nonempty (0 : Fin 2)),
    if_neg (show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by decide)]

lemma cut1_0 (x : St 2) : cutMech swMech {1} 0 x = 1 / 2 := by
  unfold cutMech
  rw [compl1, if_pos (Finset.singleton_nonempty (0 : Fin 2)),
    if_pos (Finset.mem_singleton_self (0 : Fin 2)), Finset.card_singleton, pow_one]
  simp only [cond1]
  rw [sum_St2]
  cases h : x 0 <;> simp [mk2_zero, mk2_one, sw0, h]

lemma half_fac (b : Bool) : (if b then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
  cases b <;> norm_num

lemma fac_bounds (b : Bool) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ (if b then p else 1 - p) ∧ (if b then p else 1 - p) ≤ 1 := by
  split_ifs <;> constructor <;> linarith

lemma term_le (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b * Real.log (a * b / (a * (1 / 2))) ≤ Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases ha0.eq_or_lt with ha | ha
  · rw [← ha]; simp only [zero_mul, mul_zero]; exact hl.le
  rcases hb0.eq_or_lt with hb | hb
  · rw [← hb]; simp only [zero_mul, mul_zero]; exact hl.le
  have e : a * b / (a * (1 / 2)) = 2 * b := by
    rw [div_eq_iff (by positivity)]; ring
  rw [e]
  have h1 : Real.log (2 * b) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hab : 0 ≤ a * b := by positivity
  have hab1 : a * b ≤ 1 := by nlinarith
  calc a * b * Real.log (2 * b) ≤ a * b * Real.log 2 := mul_le_mul_of_nonneg_left h1 hab
    _ ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hab1 hl.le
    _ = Real.log 2 := one_mul _

lemma swC (s : St 2) : causeRep swMech s (mk2 (s 1) (s 0)) = 1 := by
  unfold causeRep
  rw [sumC, div_one]
  cases h0 : s 0 <;> cases h1 : s 1 <;>
    norm_num [tpm2, mk2_zero, mk2_one, sw0, sw1, h0, h1]

lemma swE (s : St 2) : effectRep swMech s (mk2 (s 1) (s 0)) = 1 := by
  unfold effectRep
  cases h0 : s 0 <;> cases h1 : s 1 <;>
    norm_num [tpm2, mk2_zero, mk2_one, sw0, sw1, h0, h1]

lemma swC0 (s : St 2) : causeRep (cutMech swMech {0}) s (mk2 (s 1) (s 0)) = 1 / 2 := by
  unfold causeRep
  rw [sum_St2]
  cases h0 : s 0 <;> cases h1 : s 1 <;>
    norm_num [tpm2, cut0_0, cut0_1, mk2_zero, mk2_one, sw0, sw1, h0, h1]

lemma swE0 (s : St 2) : effectRep (cutMech swMech {0}) s (mk2 (s 1) (s 0)) = 1 / 2 := by
  unfold effectRep
  cases h0 : s 0 <;> cases h1 : s 1 <;>
    norm_num [tpm2, cut0_0, cut0_1, mk2_zero, mk2_one, sw0, sw1, h0, h1]

lemma swC1 (s : St 2) : causeRep (cutMech swMech {1}) s (mk2 (s 1) (s 0)) = 1 / 2 := by
  unfold causeRep
  rw [sum_St2]
  cases h0 : s 0 <;> cases h1 : s 1 <;>
    norm_num [tpm2, cut1_0, cut1_1, mk2_zero, mk2_one, sw0, sw1, h0, h1]

lemma swE1 (s : St 2) : effectRep (cutMech swMech {1}) s (mk2 (s 1) (s 0)) = 1 / 2 := by
  unfold effectRep
  cases h0 : s 0 <;> cases h1 : s 1 <;>
    norm_num [tpm2, cut1_0, cut1_1, mk2_zero, mk2_one, sw0, sw1, h0, h1]

lemma lb_key (P Q : St 2 → ℝ) (z : St 2) (hP : P z = 1) (hQ : Q z = 1 / 2) :
    Real.log 2 ≤ idiff P Q := by
  have h := idiff_ge P Q z
  rw [hP, hQ] at h
  have e : (1 : ℝ) * Real.log (1 / (1 / 2)) = Real.log 2 := by norm_num
  linarith

lemma adm0 : ({0} : Finset (Fin 2)).Nonempty ∧ (({0} : Finset (Fin 2))ᶜ.Nonempty ∨ 2 = 1) := by
  decide

lemma adm2 : ∀ M : Finset (Fin 2), M.Nonempty → (Mᶜ.Nonempty ∨ 2 = 1) →
    M = {0} ∨ M = {1} := by
  decide

lemma phiCut_sw0 (s : St 2) : Real.log 2 ≤ phiCut (swSys s) ({0} : Finset (Fin 2)) := by
  unfold phiCut
  exact le_min (lb_key _ _ (mk2 (s 1) (s 0)) (swC s) (swC0 s))
    (lb_key _ _ (mk2 (s 1) (s 0)) (swE s) (swE0 s))

lemma phiCut_sw1 (s : St 2) : Real.log 2 ≤ phiCut (swSys s) ({1} : Finset (Fin 2)) := by
  unfold phiCut
  exact le_min (lb_key _ _ (mk2 (s 1) (s 0)) (swC s) (swC1 s))
    (lb_key _ _ (mk2 (s 1) (s 0)) (swE s) (swE1 s))

lemma effect_le0 (s : St 2) :
    idiff (effectRep swMech s) (effectRep (cutMech swMech {0}) s) ≤ Real.log 2 := by
  unfold idiff
  apply ciSup_le
  intro y
  simp only [effectRep, tpm2, cut0_0, cut0_1, half_fac]
  obtain ⟨a0, a1⟩ := fac_bounds (y 0) (swMech 0 s) (swMech_nonneg 0 s) (swMech_le_one 0 s)
  obtain ⟨b0, b1⟩ := fac_bounds (y 1) (swMech 1 s) (swMech_nonneg 1 s) (swMech_le_one 1 s)
  exact term_le _ _ a0 a1 b0 b1

lemma bigPhi_sw_ge (s : St 2) : Real.log 2 ≤ bigPhi (swSys s) := by
  unfold bigPhi
  have : Nonempty {M : Finset (Fin (swSys s).n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ (swSys s).n = 1)} :=
    ⟨⟨({0} : Finset (Fin 2)), adm0⟩⟩
  refine le_ciInf (fun M => ?_)
  obtain ⟨M, hM, hc⟩ := M
  rcases adm2 M hM hc with h | h
  · subst h; exact phiCut_sw0 s
  · subst h; exact phiCut_sw1 s

lemma bigPhi_sw_le (s : St 2) : bigPhi (swSys s) ≤ Real.log 2 := by
  unfold bigPhi
  have hb : BddBelow (Set.range (fun M : {M : Finset (Fin (swSys s).n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ (swSys s).n = 1)} => phiCut (swSys s) M.1)) :=
    (Set.finite_range _).bddBelow
  refine le_trans (ciInf_le hb ⟨({0} : Finset (Fin 2)), adm0⟩) ?_
  show phiCut (swSys s) ({0} : Finset (Fin 2)) ≤ Real.log 2
  unfold phiCut
  exact le_trans (min_le_right _ _) (effect_le0 s)

lemma bigPhi_sw (s : St 2) : bigPhi (swSys s) = Real.log 2 :=
  le_antisymm (bigPhi_sw_le s) (bigPhi_sw_ge s)

lemma sw_phi_pos (s : St 2) : 0 < bigPhi (swSys s) := by
  rw [bigPhi_sw]; exact Real.log_pos (by norm_num)

lemma sw_iso (s : St 2) :
    CausalIso (swSys s) (swSys (s ∘ (Equiv.swap (0 : Fin 2) 1).symm)) := by
  refine ⟨Equiv.swap (0 : Fin 2) 1, ?_, rfl⟩
  intro i x
  have key : ∀ i : Fin 2, swMech (Equiv.swap (0 : Fin 2) 1 i)
      (x ∘ (Equiv.swap (0 : Fin 2) 1).symm) = swMech i x := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [Equiv.swap_apply_left, sw1, sw0, Equiv.symm_swap, Function.comp_apply,
        Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_right, sw0, sw1, Equiv.symm_swap, Function.comp_apply,
        Equiv.swap_apply_right]
  exact key i

lemma tf_swap : mk2 true false ∘ (Equiv.swap (0 : Fin 2) 1).symm = mk2 false true := by
  funext k
  revert k
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [Equiv.symm_swap, Function.comp_apply, Equiv.swap_apply_left, mk2_one, mk2_zero]
  · rw [Equiv.symm_swap, Function.comp_apply, Equiv.swap_apply_right, mk2_zero, mk2_one]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH i j hi hj
  have hPi : 0 < bigPhi (w.sys i) := by rw [hi]; exact sw_phi_pos _
  have hPj : 0 < bigPhi (w.sys j) := by rw [hj]; exact sw_phi_pos _
  obtain ⟨ci, qi, Ii⟩ := hH i hPi
  obtain ⟨cj, qj, _⟩ := hH j hPj
  have hiso : CausalIso (w.sys i) (w.sys j) := by
    rw [hi, hj, ← tf_swap]
    exact sw_iso _
  refine ⟨ci, cj, ?_, (Ii j hiso).symm⟩
  rw [qi, qj, hi, hj, bigPhi_sw, bigPhi_sw]

/-- Both one-hot swap-loop states are present, but nothing is conscious. -/
def wBad : World where
  sys := fun i => if i = 0 then swSys (mk2 true false) else swSys (mk2 false true)
  conscious := fun _ => False
  quantity := fun _ => 0
  quality := fun _ _ => 0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wBad, fun h => ?_⟩
  exact (h 0 1 (by first | rfl | simp [wBad]) (by first | rfl | simp [wBad])).1
