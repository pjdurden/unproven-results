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
/-- In this world, every system with nonzero integrated information has experience.
The amount is positive and at most n² log 2 nats (n² bits), where n is the number of
its elements. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, 0 < bigPhi (w.sys i) →
    w.conscious i ∧ 0 < w.quantity i ∧
      w.quantity i ≤ ((w.sys i).n : ℝ) ^ 2 * Real.log 2

-- @@ Proof
open Classical

lemma one_le_pow' (a : ℝ) (ha : 1 ≤ a) : ∀ k : ℕ, 1 ≤ a ^ k
  | 0 => by simp
  | k + 1 => by
    have h := one_le_pow' a ha k
    rw [pow_succ]
    nlinarith

lemma two_pow_mono {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have h1 := one_le_pow' 2 (by norm_num) d
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  nlinarith

lemma div_anti {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a / b ≤ a / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hc h) ha

lemma div_mono_num {a b c : ℝ} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc.le)

lemma prod_le_of {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg (fun i _ => h0 i)
    have hg0 : 0 ≤ g a := (h0 a).trans (h1 a)
    exact mul_le_mul (h1 a) ih hf hg0

lemma fiber_card_le {n : ℕ} (M : Finset (Fin n)) (x : St n) :
    ((Finset.univ.filter (fun z : St n => ∀ k, k ∉ M → z k = x k)).card : ℝ)
      ≤ (2 : ℝ) ^ M.card := by
  have h : (Finset.univ.filter (fun z : St n => ∀ k, k ∉ M → z k = x k)).card ≤
      (Finset.univ : Finset (M → Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun (z : St n) (k : M) => z k.1)
    · intro a _
      exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' : ∀ k, k ∉ M → a k = x k := (Finset.mem_filter.mp ha).2
      have hb' : ∀ k, k ∉ M → b k = x k := (Finset.mem_filter.mp hb).2
      funext k
      by_cases hk : k ∈ M
      · exact congrFun hab ⟨k, hk⟩
      · rw [ha' k hk, hb' k hk]
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at h
  exact_mod_cast h

lemma card_le_n {n : ℕ} (M : Finset (Fin n)) : (2 : ℝ) ^ M.card ≤ (2 : ℝ) ^ n := by
  have h := M.card_le_univ
  rw [Fintype.card_fin] at h
  exact two_pow_mono h

lemma cut_lower {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (M : Finset (Fin n)) (i : Fin n) (x : St n) :
    p i x / (2 : ℝ) ^ n ≤ cutMech p M i x := by
  have h2k : (0 : ℝ) < 2 ^ M.card := by positivity
  have hkn := card_le_n M
  by_cases hi : i ∈ (if Mᶜ.Nonempty then Mᶜ else M)
  · unfold cutMech
    rw [if_pos hi]
    have hS : p i x ≤ ∑ z : St n, (if (∀ k, k ∉ M → z k = x k) then p i z else 0) := by
      have h1 := Finset.single_le_sum (f := fun z : St n =>
          if (∀ k, k ∉ M → z k = x k) then p i z else 0)
        (fun z _ => ite_nonneg (hp0 i z) (le_refl 0)) (Finset.mem_univ x)
      simpa using h1
    calc p i x / (2 : ℝ) ^ n ≤ p i x / 2 ^ M.card := div_anti (hp0 i x) h2k hkn
      _ ≤ _ := div_mono_num hS h2k
  · unfold cutMech
    rw [if_neg hi]
    have h := div_anti (hp0 i x) one_pos (one_le_pow' 2 (by norm_num) n)
    rw [div_one] at h
    exact h

lemma cut_upper {n : ℕ} (p : Fin n → St n → ℝ)
    (hp1 : ∀ i x, p i x ≤ 1) (M : Finset (Fin n)) (i : Fin n) (x : St n) :
    (1 - p i x) / (2 : ℝ) ^ n ≤ 1 - cutMech p M i x := by
  have h2k : (0 : ℝ) < 2 ^ M.card := by positivity
  have hkn := card_le_n M
  have hx1 : 0 ≤ 1 - p i x := by linarith [hp1 i x]
  by_cases hi : i ∈ (if Mᶜ.Nonempty then Mᶜ else M)
  · unfold cutMech
    rw [if_pos hi]
    have hF : ∑ z : St n, (if (∀ k, k ∉ M → z k = x k) then (1 : ℝ) else 0)
        ≤ 2 ^ M.card := by
      rw [Finset.sum_boole]
      exact fiber_card_le M x
    have hT : 1 - p i x ≤
        ∑ z : St n, (if (∀ k, k ∉ M → z k = x k) then 1 - p i z else 0) := by
      have h1 := Finset.single_le_sum (f := fun z : St n =>
          if (∀ k, k ∉ M → z k = x k) then 1 - p i z else 0)
        (fun z _ => ite_nonneg (by linarith [hp1 i z]) (le_refl 0)) (Finset.mem_univ x)
      simpa using h1
    have hD : ∑ z : St n, (if (∀ k, k ∉ M → z k = x k) then 1 - p i z else 0)
        = ∑ z : St n, (if (∀ k, k ∉ M → z k = x k) then (1 : ℝ) else 0)
          - ∑ z : St n, (if (∀ k, k ∉ M → z k = x k) then p i z else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      split_ifs <;> ring
    have hnum : 1 - p i x ≤
        2 ^ M.card - ∑ z : St n, (if (∀ k, k ∉ M → z k = x k) then p i z else 0) := by
      linarith
    calc (1 - p i x) / (2 : ℝ) ^ n ≤ (1 - p i x) / 2 ^ M.card := div_anti hx1 h2k hkn
      _ ≤ (2 ^ M.card - ∑ z : St n, (if (∀ k, k ∉ M → z k = x k) then p i z else 0))
            / 2 ^ M.card := div_mono_num hnum h2k
      _ = _ := by rw [sub_div, div_self h2k.ne']
  · unfold cutMech
    rw [if_neg hi]
    have h := div_anti hx1 one_pos (one_le_pow' 2 (by norm_num) n)
    rw [div_one] at h
    exact h

lemma fac_nonneg {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (x y : St n) (i : Fin n) :
    0 ≤ (if y i then p i x else 1 - p i x) := by
  by_cases h : y i = true
  · rw [if_pos h]; exact hp0 i x
  · rw [if_neg h]; linarith [hp1 i x]

lemma fac_le_one {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (x y : St n) (i : Fin n) :
    (if y i then p i x else 1 - p i x) ≤ 1 := by
  by_cases h : y i = true
  · rw [if_pos h]; exact hp1 i x
  · rw [if_neg h]; linarith [hp0 i x]

lemma tpm_nonneg' {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (x y : St n) : 0 ≤ tpmOf p x y :=
  Finset.prod_nonneg (fun i _ => fac_nonneg p hp0 hp1 x y i)

lemma tpm_le_one' {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (x y : St n) : tpmOf p x y ≤ 1 := by
  unfold tpmOf
  have h : ∏ i : Fin n, (if y i then p i x else 1 - p i x) ≤ ∏ _i : Fin n, (1 : ℝ) :=
    prod_le_of Finset.univ (fun i => if y i then p i x else 1 - p i x) (fun _ => (1 : ℝ))
      (fun i => fac_nonneg p hp0 hp1 x y i) (fun i => fac_le_one p hp0 hp1 x y i)
  rw [Finset.prod_const_one] at h
  exact h

lemma factor_lower {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (M : Finset (Fin n)) (s y : St n) (i : Fin n) :
    (if y i then p i s else 1 - p i s) / (2 : ℝ) ^ n ≤
      (if y i then cutMech p M i s else 1 - cutMech p M i s) := by
  by_cases h : y i = true
  · rw [if_pos h, if_pos h]
    exact cut_lower p hp0 M i s
  · rw [if_neg h, if_neg h]
    exact cut_upper p hp1 M i s

lemma eff_lower {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (M : Finset (Fin n)) (s y : St n) :
    effectRep p s y / ((2 : ℝ) ^ n) ^ n ≤ effectRep (cutMech p M) s y := by
  unfold effectRep tpmOf
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) n
  have h : ∏ i : Fin n, ((if y i then p i s else 1 - p i s) / (2 : ℝ) ^ n) ≤
      ∏ i : Fin n, (if y i then cutMech p M i s else 1 - cutMech p M i s) :=
    prod_le_of Finset.univ
      (fun i => (if y i then p i s else 1 - p i s) / (2 : ℝ) ^ n)
      (fun i => if y i then cutMech p M i s else 1 - cutMech p M i s)
      (fun i => div_nonneg (fac_nonneg p hp0 hp1 s y i) h2)
      (fun i => factor_lower p hp0 hp1 M s y i)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  exact h

lemma idiff_le_of {n : ℕ} (P Q : St n → ℝ) (C : ℝ) (hC : 1 ≤ C)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∀ x, P x ≤ 1) (hQ : ∀ x, P x / C ≤ Q x) :
    idiff P Q ≤ Real.log C := by
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  unfold idiff
  refine ciSup_le (fun x => ?_)
  rcases (hP0 x).eq_or_lt with h | h
  · rw [← h]
    simp [hlogC]
  · have hCpos : 0 < C := by linarith
    have hQpos : 0 < Q x := lt_of_lt_of_le (div_pos h hCpos) (hQ x)
    have hratio : P x / Q x ≤ C := by
      have h1 := hQ x
      rw [div_le_iff₀ hCpos] at h1
      rw [div_le_iff₀ hQpos, mul_comm]
      exact h1
    have hlog : Real.log (P x / Q x) ≤ Real.log C :=
      Real.log_le_log (div_pos h hQpos) hratio
    calc P x * Real.log (P x / Q x) ≤ P x * Real.log C :=
          mul_le_mul_of_nonneg_left hlog (hP0 x)
      _ ≤ 1 * Real.log C := mul_le_mul_of_nonneg_right (hP1 x) hlogC
      _ = Real.log C := one_mul _

lemma phiCut_le (S : PhysSystem) (M : Finset (Fin S.n)) :
    phiCut S M ≤ Real.log (((2 : ℝ) ^ S.n) ^ S.n) := by
  unfold phiCut
  refine (min_le_right _ _).trans ?_
  exact idiff_le_of _ _ _ (one_le_pow' _ (one_le_pow' 2 (by norm_num) _) _)
    (fun x => tpm_nonneg' S.mech S.mech_nonneg S.mech_le_one S.state x)
    (fun x => tpm_le_one' S.mech S.mech_nonneg S.mech_le_one S.state x)
    (fun x => eff_lower S.mech S.mech_nonneg S.mech_le_one M S.state x)

lemma bigPhi_le (S : PhysSystem) : bigPhi S ≤ Real.log (((2 : ℝ) ^ S.n) ^ S.n) := by
  have hC : 0 ≤ Real.log (((2 : ℝ) ^ S.n) ^ S.n) :=
    Real.log_nonneg (one_le_pow' _ (one_le_pow' 2 (by norm_num) _) _)
  unfold bigPhi
  by_cases hne : Nonempty {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)}
  · obtain ⟨M⟩ := hne
    have hb : BddBelow (Set.range (fun M : {M : Finset (Fin S.n) //
        M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} => phiCut S M.1)) :=
      (Set.finite_range _).bddBelow
    exact (ciInf_le hb M).trans (phiCut_le S M.1)
  · have : IsEmpty {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} :=
      not_nonempty_iff.mp hne
    rw [Real.iInf_of_isEmpty]
    exact hC

lemma logC (n : ℕ) : Real.log (((2 : ℝ) ^ n) ^ n) = (n : ℝ) ^ 2 * Real.log 2 := by
  rw [Real.log_pow, Real.log_pow]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw i hi
  obtain ⟨hc, hq, _⟩ := hw i hi
  refine ⟨hc, ?_, ?_⟩
  · rw [hq]; exact hi
  · rw [hq]
    exact (bigPhi_le _).trans (le_of_eq (logC _))

/-- Every system is the self-copying element (Φ > 0), with 2 nats of experience. -/
def wBig : World where
  sys := fun _ => selfSys
  conscious := fun _ => True
  quantity := fun _ => 2
  quality := fun _ _ => 0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wBig, fun h => ?_⟩
  have h2 := (h 0 selfLoop_phi_pos).2.2
  have hl : Real.log 2 < 1 := by
    have h3 := Real.log_two_lt_d9
    norm_num at h3
    linarith
  change (2 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ 2 * Real.log 2 at h2
  norm_num at h2
  linarith
