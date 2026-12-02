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

/-- In every system with nonzero integrated information there is experience, of positive
amount and at most one bit (log 2 nats) per binary element; and a one-bit self-copying
memory has exactly one bit of experience. -/
def Result (w : World) : Prop :=
  (∀ i : ℕ, 0 < bigPhi (w.sys i) →
      w.conscious i ∧ 0 < w.quantity i ∧
      w.quantity i ≤ ((w.sys i).n : ℝ) * Real.log 2) ∧
  (∀ i : ℕ, w.sys i = selfSys → w.quantity i = Real.log 2)

-- @@ Proof
open Classical

lemma sum_two {n : ℕ} (s : St n) (j : Fin n) (f : St n → ℝ) :
    (∑ z : St n, if (∀ k, k ∉ ({j} : Finset (Fin n)) → z k = s k) then f z else 0)
      = f s + (if (∀ k, k ∉ ({j} : Finset (Fin n)) →
          Function.update s j (!s j) k = s k)
          then f (Function.update s j (!s j)) else 0) := by
  have hne : s ≠ Function.update s j (!s j) := by
    intro h
    have h2 : s j = !s j := by simpa using congrFun h j
    cases h3 : s j <;> simp [h3] at h2
  rw [← Finset.sum_subset
      (Finset.subset_univ ({s, Function.update s j (!s j)} : Finset (St n))) ?_,
    Finset.sum_pair hne]
  · congr 1
    first
    | exact if_pos (fun _ _ => rfl)
    | simp
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨hx1, hx2⟩ := hx
    show (if (∀ k, k ∉ ({j} : Finset (Fin n)) → x k = s k) then f x else 0) = 0
    apply if_neg
    intro hc
    by_cases hj : x j = s j
    · apply hx1
      funext k
      by_cases hk : k = j
      · rw [hk]; exact hj
      · exact hc k (by simpa using hk)
    · apply hx2
      funext k
      by_cases hk : k = j
      · rw [hk]
        have e : Function.update s j (!s j) j = !s j := by simp
        rw [e]
        revert hj
        cases x j <;> cases s j <;> simp
      · first
        | rw [Function.update_apply, if_neg hk]
        | simp [Function.update_apply, hk]
        exact hc k (by simpa using hk)

lemma sum_bounds {n : ℕ} (s : St n) (j : Fin n) (f : St n → ℝ)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    f s ≤ (∑ z : St n, if (∀ k, k ∉ ({j} : Finset (Fin n)) → z k = s k) then f z else 0) ∧
    (∑ z : St n, if (∀ k, k ∉ ({j} : Finset (Fin n)) → z k = s k) then f z else 0)
      ≤ f s + 1 := by
  rw [sum_two s j f]
  have a0 := h0 (Function.update s j (!s j))
  have a1 := h1 (Function.update s j (!s j))
  constructor <;> split_ifs <;> linarith

lemma cut_bounds {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (j i : Fin n) (s : St n) :
    p i s / 2 ≤ cutMech p {j} i s ∧ (1 - p i s) / 2 ≤ 1 - cutMech p {j} i s := by
  obtain ⟨b0, b1⟩ := sum_bounds s j (p i) (hp0 i) (hp1 i)
  have c0 := hp0 i s
  have c1 := hp1 i s
  unfold cutMech
  rw [Finset.card_singleton, pow_one]
  split_ifs <;> constructor <;> linarith

lemma prod_mono_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  revert h0 h1
  refine Finset.induction_on s (fun _ _ => by simp) ?_
  intro a s ha ih h0 h1
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  have hf : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
  have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
  have ha0 := h0 a (Finset.mem_insert_self a s)
  have ha1 := h1 a (Finset.mem_insert_self a s)
  first
  | exact mul_le_mul ha1 ih' hf (le_trans ha0 ha1)
  | nlinarith [mul_le_mul_of_nonneg_right ha1 hf,
      mul_le_mul_of_nonneg_left ih' (le_trans ha0 ha1)]

lemma prod_le_one_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  have := prod_mono_real s f (fun _ => (1 : ℝ)) h0 h1
  simpa using this

lemma effect_bounds {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (s y : St n) :
    0 ≤ effectRep p s y ∧ effectRep p s y ≤ 1 := by
  unfold effectRep tpmOf
  constructor
  · apply Finset.prod_nonneg
    intro i _
    have := hp0 i s
    have := hp1 i s
    split_ifs <;> linarith
  · apply prod_le_one_real
    · intro i _
      have := hp0 i s
      have := hp1 i s
      split_ifs <;> linarith
    · intro i _
      have := hp0 i s
      have := hp1 i s
      split_ifs <;> linarith

lemma effect_ratio {n : ℕ} (p : Fin n → St n → ℝ) (hp0 : ∀ i x, 0 ≤ p i x)
    (hp1 : ∀ i x, p i x ≤ 1) (j : Fin n) (s y : St n) :
    effectRep p s y / 2 ^ n ≤ effectRep (cutMech p {j}) s y := by
  unfold effectRep tpmOf
  have e : ∏ i : Fin n, ((if y i then p i s else 1 - p i s) / 2)
      = (∏ i : Fin n, (if y i then p i s else 1 - p i s)) / 2 ^ n := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← e]
  apply prod_mono_real
  · intro i _
    have := hp0 i s
    have := hp1 i s
    split_ifs <;> linarith
  · intro i _
    obtain ⟨h1, h2⟩ := cut_bounds p hp0 hp1 j i s
    split_ifs <;> linarith

lemma term_le (P Q : ℝ) (k : ℕ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ : P / 2 ^ k ≤ Q) :
    P * Real.log (P / Q) ≤ (k : ℝ) * Real.log 2 := by
  have hl : 0 ≤ (k : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))
  rcases eq_or_lt_of_le hP0 with h | h
  · rw [← h, zero_mul]; exact hl
  · have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hQpos : 0 < Q := lt_of_lt_of_le (div_pos h h2k) hQ
    have hratio : P / Q ≤ 2 ^ k := by
      rw [div_le_iff₀ hQpos, mul_comm]
      exact (div_le_iff₀ h2k).mp hQ
    have hlog : Real.log (P / Q) ≤ (k : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (div_pos h hQpos) hratio
    calc P * Real.log (P / Q) ≤ P * ((k : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog hP0
      _ ≤ 1 * ((k : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_right hP1 hl
      _ = (k : ℝ) * Real.log 2 := one_mul _

lemma idiff_le {n : ℕ} (P Q : St n → ℝ) (c : ℝ)
    (h : ∀ x, P x * Real.log (P x / Q x) ≤ c) : idiff P Q ≤ c := by
  unfold idiff
  exact ciSup_le h

/-- Integrated information never exceeds one bit per element. -/
theorem bigPhi_le (S : PhysSystem) : bigPhi S ≤ (S.n : ℝ) * Real.log 2 := by
  have hl : (0 : ℝ) ≤ (S.n : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  rcases Nat.eq_zero_or_pos S.n with h0 | hpos
  · have hE : IsEmpty {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} := by
      constructor
      rintro ⟨M, ⟨k, _⟩, _⟩
      have := k.isLt
      omega
    unfold bigPhi
    first
    | (rw [Real.iInf_of_isEmpty]; exact hl)
    | (simp only [iInf, Set.range_eq_empty, Real.sInf_empty]; exact hl)
  · obtain ⟨j, hj⟩ : ∃ j : Fin S.n, j.val = 0 := ⟨⟨0, hpos⟩, rfl⟩
    have hadm : ({j} : Finset (Fin S.n)).Nonempty ∧
        (({j} : Finset (Fin S.n))ᶜ.Nonempty ∨ S.n = 1) := by
      refine ⟨Finset.singleton_nonempty j, ?_⟩
      by_cases h1 : S.n = 1
      · exact Or.inr h1
      · left
        refine ⟨⟨1, by omega⟩, ?_⟩
        rw [Finset.mem_compl, Finset.mem_singleton]
        intro h
        have h' : (1 : ℕ) = j.val := congrArg Fin.val h
        omega
    have hb : BddBelow (Set.range fun M : {M : Finset (Fin S.n) //
        M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} => phiCut S M.1) :=
      (Set.finite_range _).bddBelow
    calc bigPhi S ≤ phiCut S {j} := ciInf_le hb ⟨{j}, hadm⟩
      _ ≤ idiff (effectRep S.mech S.state) (effectRep (cutMech S.mech {j}) S.state) := by
          unfold phiCut; exact min_le_right _ _
      _ ≤ (S.n : ℝ) * Real.log 2 := by
          apply idiff_le
          intro y
          obtain ⟨a0, a1⟩ := effect_bounds S.mech S.mech_nonneg S.mech_le_one S.state y
          exact term_le _ _ S.n a0 a1
            (effect_ratio S.mech S.mech_nonneg S.mech_le_one j S.state y)

lemma bigPhi_self_eq : bigPhi selfSys = Real.log 2 := by
  apply le_antisymm
  · calc bigPhi selfSys ≤ (selfSys.n : ℝ) * Real.log 2 := bigPhi_le _
      _ = Real.log 2 := by
          first
          | simp
          | norm_num [selfSys]
  · exact bigPhi_self

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨hc, hq, _⟩ := hw i hi
    refine ⟨hc, ?_, ?_⟩
    · rw [hq]; exact hi
    · rw [hq]; exact bigPhi_le _
  · have hpos : 0 < bigPhi (w.sys i) := by rw [hi]; exact selfLoop_phi_pos
    obtain ⟨_, hq, _⟩ := hw i hpos
    rw [hq, hi]
    exact bigPhi_self_eq

/-- Every system is the self-copying bit, all have experience, each of amount 5. -/
def wBig : World where
  sys := fun _ => selfSys
  conscious := fun _ => True
  quantity := fun _ => 5
  quality := fun _ _ => 0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wBig, fun h => ?_⟩
  have hl : Real.log 2 < 5 := by
    first
    | (have := Real.log_two_lt_d9; linarith)
    | (have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith)
  have e : wBig.quantity 0 = Real.log 2 := h.2 0 rfl
  have e5 : wBig.quantity 0 = 5 := rfl
  linarith
