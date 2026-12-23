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
/-- A copier of fidelity `p`: ON next with probability `p` if ON now, `1 - p` if OFF now. -/
def cpMech (p : ℝ) (_i : Fin 1) (x : St 1) : ℝ := if x 0 then p else 1 - p

lemma cpMech_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Fin 1) (x : St 1) :
    0 ≤ cpMech p i x := by
  unfold cpMech; split_ifs <;> linarith

lemma cpMech_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Fin 1) (x : St 1) :
    cpMech p i x ≤ 1 := by
  unfold cpMech; split_ifs <;> linarith

lemma cp_T (p : ℝ) : cpMech p 0 (fun _ => true) = p := by
  first
  | (simp [cpMech]; done)
  | (unfold cpMech; exact if_pos rfl)

lemma cp_F (p : ℝ) : cpMech p 0 (fun _ => false) = 1 - p := by
  first
  | (simp [cpMech]; done)
  | (unfold cpMech; exact if_neg (by decide))

lemma sum_cp (p : ℝ) : ∑ z : St 1, cpMech p 0 z = 1 := by
  rw [sum_St1, cp_T, cp_F]; ring

lemma cp_reach (p : ℝ) : 0 < ∑ a : St 1, tpmOf (cpMech p) a slState := by
  simp only [tpm_sl, sum_cp]
  norm_num

/-- The fidelity-`p` copier, currently ON. -/
abbrev copSys (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PhysSystem :=
  { n := 1
    mech := cpMech p
    mech_nonneg := cpMech_nonneg h0 h1
    mech_le_one := cpMech_le_one h0 h1
    state := slState
    reachable := cp_reach p }

/-- `S` is a fidelity-`p` copier that is currently ON. -/
def IsCopier (S : PhysSystem) (p : ℝ) : Prop :=
  ∃ (h0 : 0 ≤ p) (h1 : p ≤ 1), S = copSys p h0 h1

def Result (w : World) : Prop :=
  (∀ i : ℕ, ∀ p : ℝ, 1 / 2 < p → IsCopier (w.sys i) p →
      w.conscious i ∧ w.quantity i = p * Real.log (2 * p)) ∧
  (∀ i j : ℕ, ∀ p q : ℝ, 1 / 2 < p → p < q →
      IsCopier (w.sys i) p → IsCopier (w.sys j) q → w.quantity i < w.quantity j)

-- @@ Proof
lemma tpm_from (q : Fin 1 → St 1 → ℝ) (x y : St 1) :
    tpmOf q x y = if y 0 then q 0 x else 1 - q 0 x := by
  unfold tpmOf; rw [Fin.prod_univ_one]

lemma cp_s (p : ℝ) : cpMech p 0 slState = p := cp_T p

lemma st1_cases (x : St 1) : x = (fun _ => true) ∨ x = (fun _ => false) := by
  have h := Finset.mem_univ x
  rw [univ_St1] at h
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_singleton.mp h)

lemma idiff_St1 (P Q : St 1 → ℝ) :
    idiff P Q = max (P (fun _ => true) * Real.log (P (fun _ => true) / Q (fun _ => true)))
      (P (fun _ => false) * Real.log (P (fun _ => false) / Q (fun _ => false))) := by
  apply le_antisymm
  · unfold idiff
    apply ciSup_le
    intro x
    rcases st1_cases x with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (idiff_ge P Q _) (idiff_ge P Q _)

lemma cut_cp (p : ℝ) (x : St 1) : cutMech (cpMech p) Finset.univ 0 x = 1 / 2 := by
  have h1 : ¬ ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty := by simp
  first
  | (simp [cutMech, h1, sum_cp]; done)
  | (norm_num [cutMech, h1, sum_cp]; done)
  | (have h2 : (0 : Fin 1) ∈ (if ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty
        then (Finset.univ : Finset (Fin 1))ᶜ else Finset.univ) := by
       rw [if_neg h1]; exact Finset.mem_univ _
     have h3 : ∀ z : St 1,
         (if (∀ k, k ∉ (Finset.univ : Finset (Fin 1)) → z k = x k)
           then cpMech p 0 z else 0) = cpMech p 0 z :=
       fun z => if_pos (fun k hk => absurd (Finset.mem_univ k) hk)
     rw [cutMech, if_pos h2, Finset.sum_congr rfl (fun z _ => h3 z), sum_cp]
     norm_num)

lemma cpC (p : ℝ) (x : St 1) : causeRep (cpMech p) slState x = cpMech p 0 x := by
  unfold causeRep
  simp only [tpm_sl, sum_cp, div_one]

lemma cpC' (p : ℝ) (x : St 1) :
    causeRep (cutMech (cpMech p) Finset.univ) slState x = 1 / 2 := by
  unfold causeRep
  simp only [tpm_sl, cut_cp, sum_St1]
  norm_num

lemma cpE (p : ℝ) (y : St 1) : effectRep (cpMech p) slState y = cpMech p 0 y := by
  unfold effectRep
  rw [tpm_from, cp_s]
  try rfl

lemma cpE' (p : ℝ) (y : St 1) :
    effectRep (cutMech (cpMech p) Finset.univ) slState y = 1 / 2 := by
  unfold effectRep
  rw [tpm_from, cut_cp]
  split_ifs <;> norm_num

lemma idiff_cp (p : ℝ) (hp : 1 / 2 < p) (h1 : p ≤ 1) (P Q : St 1 → ℝ)
    (hP : ∀ x, P x = cpMech p 0 x) (hQ : ∀ x, Q x = 1 / 2) :
    idiff P Q = p * Real.log (2 * p) := by
  rw [idiff_St1, hP, hP, hQ, hQ, cp_T, cp_F]
  have e1 : p / (1 / 2 : ℝ) = 2 * p := by ring
  have e2 : (1 - p) / (1 / 2 : ℝ) = 2 * (1 - p) := by ring
  rw [e1, e2]
  apply max_eq_left
  have a : 0 ≤ p * Real.log (2 * p) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have b : Real.log (2 * (1 - p)) ≤ 0 := by
    first
    | exact Real.log_nonpos (by linarith) (by linarith)
    | exact Real.log_nonpos (by linarith)
  have c := mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr b)
  nlinarith

lemma phiCut_cp (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hp : 1 / 2 < p) :
    phiCut (copSys p h0 h1) Finset.univ = p * Real.log (2 * p) := by
  show min (idiff (causeRep (cpMech p) slState)
        (causeRep (cutMech (cpMech p) Finset.univ) slState))
      (idiff (effectRep (cpMech p) slState)
        (effectRep (cutMech (cpMech p) Finset.univ) slState)) = p * Real.log (2 * p)
  rw [idiff_cp p hp h1 (causeRep (cpMech p) slState)
        (causeRep (cutMech (cpMech p) Finset.univ) slState) (cpC p) (cpC' p),
      idiff_cp p hp h1 (effectRep (cpMech p) slState)
        (effectRep (cutMech (cpMech p) Finset.univ) slState) (cpE p) (cpE' p),
      min_self]

lemma bigPhi_cp (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hp : 1 / 2 < p) :
    bigPhi (copSys p h0 h1) = p * Real.log (2 * p) := by
  have : Nonempty {M : Finset (Fin (copSys p h0 h1).n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ (copSys p h0 h1).n = 1)} :=
    ⟨⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩⟩
  unfold bigPhi
  apply le_antisymm
  · refine ciInf_le_of_le ?_ ⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩ ?_
    · exact (Set.finite_range _).bddBelow
    · exact (phiCut_cp p h0 h1 hp).le
  · refine le_ciInf (fun M => ?_)
    obtain ⟨M, ⟨j, hj⟩, _⟩ := M
    have hM : M = Finset.univ := by
      ext k
      simp only [Finset.mem_univ, iff_true]
      rw [Subsingleton.elim (α := Fin 1) k j]
      exact hj
    subst hM
    exact (phiCut_cp p h0 h1 hp).ge

lemma cp_mono {p q : ℝ} (hp : 1 / 2 < p) (hpq : p < q) :
    p * Real.log (2 * p) < q * Real.log (2 * q) := by
  have hl : 0 < Real.log (2 * p) := Real.log_pos (by linarith)
  have hl2 : Real.log (2 * p) < Real.log (2 * q) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hq : 0 < q := by linarith
  calc p * Real.log (2 * p) < q * Real.log (2 * p) := mul_lt_mul_of_pos_right hpq hl
    _ < q * Real.log (2 * q) := mul_lt_mul_of_pos_left hl2 hq

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  have key : ∀ i : ℕ, ∀ p : ℝ, 1 / 2 < p → IsCopier (w.sys i) p →
      w.conscious i ∧ w.quantity i = p * Real.log (2 * p) := by
    rintro i p hp ⟨h0, h1, hS⟩
    have hphi : bigPhi (w.sys i) = p * Real.log (2 * p) := by
      rw [hS]; exact bigPhi_cp p h0 h1 hp
    have hpos : 0 < bigPhi (w.sys i) := by
      rw [hphi]; exact mul_pos (by linarith) (Real.log_pos (by linarith))
    obtain ⟨hc, hq, _⟩ := hH i hpos
    exact ⟨hc, hq.trans hphi⟩
  refine ⟨key, ?_⟩
  intro i j p q hp hpq hi hj
  rw [(key i p hp hi).2, (key j q (by linarith) hj).2]
  exact cp_mono hp hpq

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ sys := fun _ => copSys 1 zero_le_one le_rfl
            conscious := fun _ => False
            quantity := fun _ => 0
            quality := fun _ _ => 0 }, ?_⟩
  intro h
  exact (h.1 0 1 (by norm_num) ⟨zero_le_one, le_rfl, rfl⟩).1
