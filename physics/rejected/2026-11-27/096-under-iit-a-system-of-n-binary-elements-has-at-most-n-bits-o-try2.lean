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
/-- Under IIT, every system with positive integrated information has a positive amount
of experience, and that amount is at most n² bits (n² · ln 2 nats), where n is the
number of binary elements of the system. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, 0 < bigPhi (w.sys i) →
    0 < w.quantity i ∧ w.quantity i ≤ ((w.sys i).n : ℝ) ^ 2 * Real.log 2

-- @@ Proof
open Classical

lemma one_le_two_pow' (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    linarith

lemma card_le' {n : ℕ} (M : Finset (Fin n)) : M.card ≤ n := by
  simpa using Finset.card_le_univ M

lemma count_agree {n : ℕ} (M : Finset (Fin n)) (s : St n) :
    (Finset.univ.filter (fun z : St n => ∀ k, k ∉ M → z k = s k)).card
      = 2 ^ M.card := by
  have e : {z : St n // ∀ k, k ∉ M → z k = s k} ≃ (M → Bool) :=
    { toFun := fun z k => z.1 k.1
      invFun := fun g => ⟨fun k => if h : k ∈ M then g ⟨k, h⟩ else s k,
        fun k hk => by simp [hk]⟩
      left_inv := fun z => by
        apply Subtype.ext
        funext k
        by_cases h : k ∈ M
        · simp [h]
        · simp [h, z.2 k h]
      right_inv := fun g => by
        funext k
        simp [k.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp

lemma sum_agree {n : ℕ} (M : Finset (Fin n)) (s : St n) :
    (∑ z : St n, if (∀ k, k ∉ M → z k = s k) then (1 : ℝ) else 0) = 2 ^ M.card := by
  rw [Finset.sum_boole, count_agree]
  norm_num

lemma le_sum_agree {n : ℕ} (M : Finset (Fin n)) (s : St n) (g : St n → ℝ)
    (hg : ∀ z, 0 ≤ g z) :
    g s ≤ ∑ z : St n, (if (∀ k, k ∉ M → z k = s k) then g z else 0) := by
  have hs : (if (∀ k, k ∉ M → s k = s k) then g s else 0) = g s :=
    if_pos (fun _ _ => rfl)
  rw [← hs]
  exact Finset.single_le_sum
    (f := fun z : St n => if (∀ k, k ∉ M → z k = s k) then g z else 0)
    (fun z _ => by
      show 0 ≤ (if (∀ k, k ∉ M → z k = s k) then g z else 0)
      split_ifs
      exacts [hg z, le_refl 0])
    (Finset.mem_univ s)

lemma one_sub_agree {n : ℕ} (M : Finset (Fin n)) (s : St n) (g : St n → ℝ) :
    1 - (∑ z : St n, if (∀ k, k ∉ M → z k = s k) then g z else 0) / 2 ^ M.card
      = (∑ z : St n, if (∀ k, k ∉ M → z k = s k) then 1 - g z else 0)
          / 2 ^ M.card := by
  have h := sum_agree M s
  have hsplit : (∑ z : St n, if (∀ k, k ∉ M → z k = s k) then (1 : ℝ) else 0)
      = (∑ z : St n, if (∀ k, k ∉ M → z k = s k) then g z else 0)
        + (∑ z : St n, if (∀ k, k ∉ M → z k = s k) then 1 - g z else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> ring
  have hm : (2 : ℝ) ^ M.card ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [eq_div_iff hm, sub_mul, one_mul, div_mul_cancel₀ _ hm]
  linarith

lemma scale {m n : ℕ} (hmn : m ≤ n) {a T : ℝ} (ha : a ≤ T) (ha0 : 0 ≤ a) :
    a ≤ 2 ^ n * (T / 2 ^ m) := by
  have hT : 0 ≤ T := ha0.trans ha
  have hmn' : m + (n - m) = n := by omega
  have h2 : (2 : ℝ) ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← pow_add, hmn']
  have hm : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : (2 : ℝ) ^ n * (T / 2 ^ m) = 2 ^ (n - m) * T := by
    rw [h2, div_eq_mul_inv]
    calc (2 : ℝ) ^ m * 2 ^ (n - m) * (T * (2 ^ m)⁻¹)
        = 2 ^ (n - m) * T * (2 ^ m * (2 ^ m)⁻¹) := by ring
      _ = 2 ^ (n - m) * T := by rw [mul_inv_cancel₀ hm, mul_one]
  rw [h3]
  exact ha.trans (le_mul_of_one_le_left hT (one_le_two_pow' _))

lemma cut_lo {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (M : Finset (Fin n)) (i : Fin n) (s : St n) :
    p i s ≤ 2 ^ n * cutMech p M i s := by
  unfold cutMech
  split_ifs
  all_goals first
    | exact scale (card_le' M) (le_sum_agree M s (p i) (hp0 i)) (hp0 i s)
    | exact le_mul_of_one_le_left (hp0 i s) (one_le_two_pow' n)

lemma cut_hi {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (M : Finset (Fin n)) (i : Fin n) (s : St n) :
    1 - p i s ≤ 2 ^ n * (1 - cutMech p M i s) := by
  have _h0 := hp0
  unfold cutMech
  split_ifs
  all_goals first
    | (rw [one_sub_agree M s (p i)]
       exact scale (card_le' M)
         (le_sum_agree M s (fun z => 1 - p i z) (fun z => sub_nonneg.mpr (hp1 i z)))
         (sub_nonneg.mpr (hp1 i s)))
    | exact le_mul_of_one_le_left (sub_nonneg.mpr (hp1 i s)) (one_le_two_pow' n)

lemma prod_le_gen {n : ℕ} (f g : Fin n → ℝ) (h0 : ∀ j, 0 ≤ f j)
    (h1 : ∀ j, f j ≤ g j) (s : Finset (Fin n)) :
    ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
  induction s using Finset.induction_on
  · simp
  · rename_i a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hP : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg (fun j _ => h0 j)
    have hQ : 0 ≤ ∏ j ∈ s, g j := hP.trans ih
    calc f a * ∏ j ∈ s, f j ≤ f a * ∏ j ∈ s, g j :=
          mul_le_mul_of_nonneg_left ih (h0 a)
      _ ≤ g a * ∏ j ∈ s, g j := mul_le_mul_of_nonneg_right (h1 a) hQ

lemma prod_le_aux {n : ℕ} (f g : Fin n → ℝ) (h0 : ∀ j, 0 ≤ f j)
    (h1 : ∀ j, f j ≤ g j) : ∏ j, f j ≤ ∏ j, g j :=
  prod_le_gen f g h0 h1 Finset.univ

lemma fac_bounds (S : PhysSystem) (b : Bool) (i : Fin S.n) :
    0 ≤ (if b then S.mech i S.state else 1 - S.mech i S.state) ∧
      (if b then S.mech i S.state else 1 - S.mech i S.state) ≤ 1 := by
  have h0 := S.mech_nonneg i S.state
  have h1 := S.mech_le_one i S.state
  split_ifs <;> constructor <;> linarith

lemma eff_nonneg (S : PhysSystem) (y : St S.n) :
    0 ≤ effectRep S.mech S.state y := by
  unfold effectRep tpmOf
  exact Finset.prod_nonneg (fun i _ => (fac_bounds S (y i) i).1)

lemma eff_le_one (S : PhysSystem) (y : St S.n) :
    effectRep S.mech S.state y ≤ 1 := by
  unfold effectRep tpmOf
  calc (∏ i, (if y i then S.mech i S.state else 1 - S.mech i S.state))
      ≤ ∏ _i : Fin S.n, (1 : ℝ) :=
        prod_le_aux (fun i => if y i then S.mech i S.state else 1 - S.mech i S.state)
          (fun _ => (1 : ℝ))
          (fun i => (fac_bounds S (y i) i).1)
          (fun i => (fac_bounds S (y i) i).2)
    _ = 1 := by simp

lemma eff_ratio (S : PhysSystem) (M : Finset (Fin S.n)) (y : St S.n) :
    effectRep S.mech S.state y
      ≤ ((2 : ℝ) ^ S.n) ^ S.n * effectRep (cutMech S.mech M) S.state y := by
  unfold effectRep tpmOf
  have h : ∀ i : Fin S.n,
      (if y i then S.mech i S.state else 1 - S.mech i S.state)
        ≤ (2 : ℝ) ^ S.n * (if y i then cutMech S.mech M i S.state
            else 1 - cutMech S.mech M i S.state) := by
    intro i
    have hlo := cut_lo S.mech S.mech_nonneg M i S.state
    have hhi := cut_hi S.mech S.mech_nonneg S.mech_le_one M i S.state
    cases hb : y i
    · simpa using hhi
    · simpa using hlo
  calc (∏ i, (if y i then S.mech i S.state else 1 - S.mech i S.state))
      ≤ ∏ i, ((2 : ℝ) ^ S.n * (if y i then cutMech S.mech M i S.state
            else 1 - cutMech S.mech M i S.state)) :=
        prod_le_aux (fun i => if y i then S.mech i S.state else 1 - S.mech i S.state)
          (fun i => (2 : ℝ) ^ S.n * (if y i then cutMech S.mech M i S.state
            else 1 - cutMech S.mech M i S.state))
          (fun i => (fac_bounds S (y i) i).1) h
    _ = ((2 : ℝ) ^ S.n) ^ S.n * ∏ i, (if y i then cutMech S.mech M i S.state
            else 1 - cutMech S.mech M i S.state) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

lemma term_le (P Q K : ℝ) (hK : 1 ≤ K) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hPQ : P ≤ K * Q) : P * Real.log (P / Q) ≤ Real.log K := by
  rcases hP0.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.log_nonneg hK
  · have hQ : 0 < Q := by
      by_contra hQ
      have hQ' : Q ≤ 0 := not_lt.mp hQ
      nlinarith
    have hr : P / Q ≤ K := (div_le_iff₀ hQ).2 hPQ
    have hl : Real.log (P / Q) ≤ Real.log K := Real.log_le_log (div_pos h hQ) hr
    calc P * Real.log (P / Q) ≤ P * Real.log K := mul_le_mul_of_nonneg_left hl h.le
      _ ≤ Real.log K := mul_le_of_le_one_left (Real.log_nonneg hK) hP1

lemma idiff_eff_le (S : PhysSystem) (M : Finset (Fin S.n)) :
    idiff (effectRep S.mech S.state) (effectRep (cutMech S.mech M) S.state)
      ≤ (S.n : ℝ) ^ 2 * Real.log 2 := by
  have hK : (1 : ℝ) ≤ ((2 : ℝ) ^ S.n) ^ S.n := by
    rw [← pow_mul]
    exact one_le_two_pow' _
  have hlog : Real.log (((2 : ℝ) ^ S.n) ^ S.n) = (S.n : ℝ) ^ 2 * Real.log 2 := by
    rw [Real.log_pow, Real.log_pow]
    ring
  unfold idiff
  apply ciSup_le
  intro y
  rw [← hlog]
  exact term_le _ _ _ hK (eff_nonneg S y) (eff_le_one S y) (eff_ratio S M y)

lemma phiCut_le (S : PhysSystem) (M : Finset (Fin S.n)) :
    phiCut S M ≤ (S.n : ℝ) ^ 2 * Real.log 2 := by
  unfold phiCut
  exact (min_le_right _ _).trans (idiff_eff_le S M)

lemma bigPhi_le (S : PhysSystem) : bigPhi S ≤ (S.n : ℝ) ^ 2 * Real.log 2 := by
  have hb : (0 : ℝ) ≤ (S.n : ℝ) ^ 2 * Real.log 2 :=
    mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num))
  unfold bigPhi
  rcases isEmpty_or_nonempty
      {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} with h | h
  · have := h
    rw [Real.iInf_of_isEmpty]
    exact hb
  · obtain ⟨M⟩ := h
    refine le_trans (ciInf_le ?_ M) ?_
    · exact (Set.finite_range _).bddBelow
    · exact phiCut_le S M.1

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw i hpos
  obtain ⟨_, hq, _⟩ := hw i hpos
  refine ⟨?_, ?_⟩
  · rw [hq]
    exact hpos
  · rw [hq]
    exact bigPhi_le (w.sys i)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ sys := fun _ => selfSys
            conscious := fun _ => True
            quantity := fun _ => 2
            quality := fun _ _ => 0 }, fun h => ?_⟩
  have h1 : (2 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ 2 * Real.log 2 := (h 0 selfLoop_phi_pos).2
  have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : ((1 : ℕ) : ℝ) ^ 2 * Real.log 2 = Real.log 2 := by norm_num
  linarith
