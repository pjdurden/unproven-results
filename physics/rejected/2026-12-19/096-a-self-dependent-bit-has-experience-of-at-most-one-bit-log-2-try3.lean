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
/-- The mechanism of the system depends on the state at all. For `n = 1` this means
the element depends on its own present state. -/
def DependsOnSelf (S : PhysSystem) : Prop :=
  ∃ (k : Fin S.n) (x y : St S.n), S.mech k x ≠ S.mech k y

/-- Every one-bit system whose next state depends on its present state has experience,
of strictly positive quantity, never exceeding one bit (log 2 nats). -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, (w.sys i).n = 1 → DependsOnSelf (w.sys i) →
    w.conscious i ∧ 0 < w.quantity i ∧ w.quantity i ≤ Real.log 2

-- @@ Proof
open Classical

lemma st1_cases (z : St 1) : z = (fun _ => true) ∨ z = (fun _ => false) := by
  have h : z ∈ (Finset.univ : Finset (St 1)) := Finset.mem_univ z
  rw [univ_St1] at h
  rcases Finset.mem_insert.mp h with h' | h'
  · exact Or.inl h'
  · exact Or.inr (Finset.mem_singleton.mp h')

lemma tpm1 (q : Fin 1 → St 1 → ℝ) (x y : St 1) :
    tpmOf q x y = if y 0 = true then q 0 x else 1 - q 0 x := by
  unfold tpmOf; rw [Fin.prod_univ_one]

lemma eff1 (q : Fin 1 → St 1 → ℝ) (s y : St 1) :
    effectRep q s y = if y 0 = true then q 0 s else 1 - q 0 s := tpm1 q s y

lemma effT (q : Fin 1 → St 1 → ℝ) (s : St 1) :
    effectRep q s (fun _ => true) = q 0 s := by simp [eff1]

lemma effF (q : Fin 1 → St 1 → ℝ) (s : St 1) :
    effectRep q s (fun _ => false) = 1 - q 0 s := by simp [eff1]

lemma tpm_nonneg {n : ℕ} (p : Fin n → St n → ℝ) (h0 : ∀ i x, 0 ≤ p i x)
    (h1 : ∀ i x, p i x ≤ 1) (x y : St n) : 0 ≤ tpmOf p x y := by
  unfold tpmOf
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact h0 i x
  · linarith [h1 i x]

lemma cut1 (p : Fin 1 → St 1 → ℝ) (x : St 1) :
    cutMech p Finset.univ 0 x = (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2 := by
  have h1 : ¬ ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty := by simp
  first
  | (simp [cutMech, h1, sum_St1]; done)
  | (have h2 : (0 : Fin 1) ∈ (if ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty
        then (Finset.univ : Finset (Fin 1))ᶜ else Finset.univ) := by
       rw [if_neg h1]; exact Finset.mem_univ _
     have h3 : ∀ z : St 1,
         (if (∀ k, k ∉ (Finset.univ : Finset (Fin 1)) → z k = x k)
           then p 0 z else 0) = p 0 z :=
       fun z => if_pos (fun k hk => absurd (Finset.mem_univ k) hk)
     rw [cutMech, if_pos h2, Finset.sum_congr rfl (fun z _ => h3 z), sum_St1]
     first | (norm_num; done) | (simp; done))

lemma ab_ne (p : Fin 1 → St 1 → ℝ) (hd : ∃ (k : Fin 1) (x y : St 1), p k x ≠ p k y) :
    p 0 (fun _ => true) ≠ p 0 (fun _ => false) := by
  intro hab
  obtain ⟨k, x, y, hxy⟩ := hd
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  apply hxy
  rcases st1_cases x with rfl | rfl <;> rcases st1_cases y with rfl | rfl <;>
    first | rfl | exact hab | exact hab.symm

lemma m_pos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) : 0 < a + b := by
  rcases lt_or_eq_of_le (add_nonneg ha hb) with h | h
  · exact h
  · exfalso; apply hab; linarith

lemma m_lt (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) (hab : a ≠ b) : a + b < 2 := by
  rcases lt_or_eq_of_le (by linarith : a + b ≤ 2) with h | h
  · exact h
  · exfalso; apply hab; linarith

lemma half_of (K : ℝ) (hK : K ≠ 0) : K / (K + K) = 1 / 2 := by
  have h2 : K + K ≠ 0 := by intro h; apply hK; linarith
  rw [div_eq_iff h2]; ring

lemma causeQ (p : Fin 1 → St 1 → ℝ) (s x : St 1)
    (hK : (if s 0 = true then (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2
      else 1 - (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2) ≠ 0) :
    causeRep (cutMech p Finset.univ) s x = 1 / 2 := by
  unfold causeRep
  simp only [tpm1, cut1, sum_St1]
  exact half_of _ hK

lemma pos_term {q r : ℝ} (hq : 0 < q) (hqr : q < r) : 0 < r * Real.log (r / q) :=
  mul_pos (hq.trans hqr) (Real.log_pos ((one_lt_div hq).mpr hqr))

lemma idiff_pos_of {P Q : St 1 → ℝ} (x : St 1) (hq : 0 < Q x) (h : Q x < P x) :
    0 < idiff P Q :=
  lt_of_lt_of_le (pos_term hq h) (idiff_ge P Q x)

lemma idiff_le_log2 {P Q : St 1 → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∀ x, P x ≤ 1)
    (hQ : ∀ x, Q x = 1 / 2) : idiff P Q ≤ Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold idiff
  refine ciSup_le (fun x => ?_)
  show P x * Real.log (P x / Q x) ≤ Real.log 2
  rw [hQ x]
  have h2 : P x / (1 / 2) = 2 * P x := by ring
  rw [h2]
  rcases eq_or_lt_of_le (hP0 x) with h | h
  · rw [← h, zero_mul]; exact hlog2.le
  · have hl : Real.log (2 * P x) ≤ Real.log 2 := by
      first
      | exact Real.log_le_log (by linarith) (by linarith [hP1 x])
      | exact (Real.log_le_log_iff (by linarith) (by norm_num)).mpr (by linarith [hP1 x])
    calc P x * Real.log (2 * P x) ≤ P x * Real.log 2 := mul_le_mul_of_nonneg_left hl h.le
      _ ≤ Real.log 2 := mul_le_of_le_one_left hlog2.le (hP1 x)

lemma eff_pos (p : Fin 1 → St 1 → ℝ) (s : St 1)
    (hm0 : 0 < (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2)
    (hm1 : (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2 < 1)
    (hc : p 0 s ≠ (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2) :
    0 < idiff (effectRep p s) (effectRep (cutMech p Finset.univ) s) := by
  rcases lt_trichotomy (p 0 s) ((p 0 (fun _ => true) + p 0 (fun _ => false)) / 2)
    with h | h | h
  · apply idiff_pos_of (fun _ => false)
    · rw [effF, cut1]; linarith
    · rw [effF, effF, cut1]; linarith
  · exact absurd h hc
  · apply idiff_pos_of (fun _ => true)
    · rw [effT, cut1]; exact hm0
    · rw [effT, effT, cut1]; linarith

lemma cause_pos (p : Fin 1 → St 1 → ℝ) (s : St 1)
    (htn : ∀ x, 0 ≤ tpmOf p x s)
    (huv : tpmOf p (fun _ => true) s ≠ tpmOf p (fun _ => false) s)
    (hK : (if s 0 = true then (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2
      else 1 - (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2) ≠ 0) :
    0 < idiff (causeRep p s) (causeRep (cutMech p Finset.univ) s) := by
  have hsum : ∑ a : St 1, tpmOf p a s
      = tpmOf p (fun _ => true) s + tpmOf p (fun _ => false) s := sum_St1 _
  have hT := htn (fun _ => true)
  have hF := htn (fun _ => false)
  rcases lt_trichotomy (tpmOf p (fun _ => true) s) (tpmOf p (fun _ => false) s)
    with h | h | h
  · have hpos : 0 < tpmOf p (fun _ => true) s + tpmOf p (fun _ => false) s := by
      linarith
    apply idiff_pos_of (fun _ => false)
    · rw [causeQ p s _ hK]; norm_num
    · rw [causeQ p s _ hK]
      unfold causeRep
      rw [hsum]
      first
      | (rw [lt_div_iff₀ hpos]; linarith)
      | (rw [lt_div_iff hpos]; linarith)
  · exact absurd h huv
  · have hpos : 0 < tpmOf p (fun _ => true) s + tpmOf p (fun _ => false) s := by
      linarith
    apply idiff_pos_of (fun _ => true)
    · rw [causeQ p s _ hK]; norm_num
    · rw [causeQ p s _ hK]
      unfold causeRep
      rw [hsum]
      first
      | (rw [lt_div_iff₀ hpos]; linarith)
      | (rw [lt_div_iff hpos]; linarith)

lemma bigPhi_one (p : Fin 1 → St 1 → ℝ) (h0 : ∀ i x, 0 ≤ p i x) (h1 : ∀ i x, p i x ≤ 1)
    (s : St 1) (hr : 0 < ∑ a : St 1, tpmOf p a s) :
    bigPhi ⟨1, p, h0, h1, s, hr⟩ = phiCut ⟨1, p, h0, h1, s, hr⟩ Finset.univ := by
  unfold bigPhi
  apply le_antisymm
  · refine ciInf_le ?_ (⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩ :
      {M : Finset (Fin 1) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ (1 : ℕ) = 1)})
    exact (Set.finite_range _).bddBelow
  · have : Nonempty {M : Finset (Fin 1) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ (1 : ℕ) = 1)} :=
      ⟨⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩⟩
    refine le_ciInf (fun M => ?_)
    obtain ⟨M, ⟨j, hj⟩, _⟩ := M
    have hM : M = Finset.univ := by
      ext k
      simp only [Finset.mem_univ, iff_true]
      rw [Subsingleton.elim (α := Fin 1) k j]
      exact hj
    subst hM
    exact le_rfl

theorem oneBit1 (p : Fin 1 → St 1 → ℝ) (h0 : ∀ i x, 0 ≤ p i x) (h1 : ∀ i x, p i x ≤ 1)
    (s : St 1) (hr : 0 < ∑ a : St 1, tpmOf p a s)
    (hd : ∃ (k : Fin 1) (x y : St 1), p k x ≠ p k y) :
    0 < bigPhi ⟨1, p, h0, h1, s, hr⟩ ∧ bigPhi ⟨1, p, h0, h1, s, hr⟩ ≤ Real.log 2 := by
  have hab := ab_ne p hd
  have hm0 : 0 < (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2 := by
    have := m_pos _ _ (h0 0 (fun _ => true)) (h0 0 (fun _ => false)) hab; linarith
  have hm1 : (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2 < 1 := by
    have := m_lt _ _ (h1 0 (fun _ => true)) (h1 0 (fun _ => false)) hab; linarith
  have hK : (if s 0 = true then (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2
      else 1 - (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2) ≠ 0 := by
    split_ifs <;> intro h <;> linarith
  have hc : p 0 s ≠ (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2 := by
    intro h; apply hab
    rcases st1_cases s with rfl | rfl <;> linarith
  have huv : tpmOf p (fun _ => true) s ≠ tpmOf p (fun _ => false) s := by
    rw [tpm1, tpm1]
    split_ifs
    · exact hab
    · intro h; apply hab; linarith
  have htn : ∀ x, 0 ≤ tpmOf p x s := fun x => tpm_nonneg p h0 h1 x s
  have hpos : 0 < phiCut ⟨1, p, h0, h1, s, hr⟩ Finset.univ := by
    show 0 < min (idiff (causeRep p s) (causeRep (cutMech p Finset.univ) s))
      (idiff (effectRep p s) (effectRep (cutMech p Finset.univ) s))
    exact lt_min (cause_pos p s htn huv hK) (eff_pos p s hm0 hm1 hc)
  have hle : phiCut ⟨1, p, h0, h1, s, hr⟩ Finset.univ ≤ Real.log 2 := by
    show min (idiff (causeRep p s) (causeRep (cutMech p Finset.univ) s))
      (idiff (effectRep p s) (effectRep (cutMech p Finset.univ) s)) ≤ Real.log 2
    refine le_trans (min_le_left _ _) ?_
    apply idiff_le_log2
    · intro x; unfold causeRep; exact div_nonneg (htn x) hr.le
    · intro x
      unfold causeRep
      have hle' : tpmOf p x s ≤ ∑ a : St 1, tpmOf p a s :=
        Finset.single_le_sum (f := fun a => tpmOf p a s) (fun a _ => htn a)
          (Finset.mem_univ x)
      first
      | exact (div_le_one hr).mpr hle'
      | exact (div_le_one₀ hr).mpr hle'
      | exact div_le_one_of_le₀ hle' hr.le
    · intro x; exact causeQ p s x hK
  rw [bigPhi_one p h0 h1 s hr]
  exact ⟨hpos, hle⟩

theorem oneBit (S : PhysSystem) (hn : S.n = 1) (hd : DependsOnSelf S) :
    0 < bigPhi S ∧ bigPhi S ≤ Real.log 2 := by
  obtain ⟨n, mech, h0, h1, st, hr⟩ := S
  have hn' : n = 1 := hn
  subst hn'
  exact oneBit1 mech h0 h1 st hr hd

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH i hn hd
  obtain ⟨hpos, hle⟩ := oneBit (w.sys i) hn hd
  obtain ⟨hc, hq, _⟩ := hH i hpos
  refine ⟨hc, ?_, ?_⟩
  · rw [hq]; exact hpos
  · rw [hq]; exact hle

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  have hd : DependsOnSelf selfSys :=
    ⟨(0 : Fin 1), (fun _ => true : St 1), (fun _ => false : St 1), by
      show slMech 0 (fun _ => true) ≠ slMech 0 (fun _ => false)
      simp [slMech]⟩
  exact (h 0 rfl hd).1
