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

/-- The latch: if ON it stays ON for certain; if it were OFF it would switch ON with
probability `q`. -/
def latchMech (q : ℝ) (_i : Fin 1) (x : St 1) : ℝ := if x 0 = true then 1 else q

lemma latch_nonneg {q : ℝ} (h0 : 0 ≤ q) (i : Fin 1) (x : St 1) :
    0 ≤ latchMech q i x := by
  unfold latchMech
  split_ifs
  · exact zero_le_one
  · exact h0

lemma latch_le_one {q : ℝ} (h1 : q ≤ 1) (i : Fin 1) (x : St 1) :
    latchMech q i x ≤ 1 := by
  unfold latchMech
  split_ifs
  · exact le_refl _
  · exact h1

lemma latch_sum (q : ℝ) : ∑ z : St 1, latchMech q 0 z = 1 + q := by
  rw [sum_St1]
  simp [latchMech]

lemma latch_reach {q : ℝ} (h0 : 0 ≤ q) :
    0 < ∑ a : St 1, tpmOf (latchMech q) a slState := by
  simp only [tpm_sl, latch_sum]
  linarith

/-- The latch as a physical system, currently ON. -/
abbrev latch (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : PhysSystem :=
  { n := 1
    mech := latchMech q
    mech_nonneg := latch_nonneg h0
    mech_le_one := latch_le_one h1
    state := slState
    reachable := latch_reach h0 }

/-- `S` is a latch, currently ON, whose unrealised switching probability is `q < 1`. -/
def IsLatch (S : PhysSystem) (q : ℝ) : Prop :=
  ∃ (h0 : 0 ≤ q) (h1 : q < 1), S = latch q h0 h1.le

/-- The complete life of a system: the probability that, starting from its current state,
its states at times `0, ..., T` are those listed by the history `h`
(`h k i` is the value of element `i` at time `k`). -/
def life (S : PhysSystem) (T : ℕ) (h : ℕ → ℕ → Bool) : ℝ :=
  if (fun i : Fin S.n => h 0 (i : ℕ)) = S.state then
    ∏ k ∈ Finset.range T,
      tpmOf S.mech (fun i : Fin S.n => h k (i : ℕ)) (fun i : Fin S.n => h (k + 1) (i : ℕ))
  else 0

/-- The amount of experience of a latch determines its unrealised probability through one
fixed rule `G`. Yet latches with different such probabilities have identical lives and
different amounts of experience, so no rule `E` reading lives gives the amount. -/
def Result (w : World) : Prop :=
  (∃ G : ℝ → ℝ, ∀ (i : ℕ) (q : ℝ), IsLatch (w.sys i) q →
      w.conscious i ∧ G (w.quantity i) = q) ∧
  (∀ (i j : ℕ) (p q : ℝ), IsLatch (w.sys i) p → IsLatch (w.sys j) q → p < q →
      w.quantity j < w.quantity i ∧
      life (w.sys i) = life (w.sys j) ∧
      ∀ E : (ℕ → (ℕ → ℕ → Bool) → ℝ) → ℝ,
        ¬ (E (life (w.sys i)) = w.quantity i ∧ E (life (w.sys j)) = w.quantity j))

-- @@ Proof
open Classical

def offS : St 1 := fun _ => false

lemma St1_cases (x : St 1) : x = slState ∨ x = offS := by
  cases h : x 0
  · right
    funext k
    rw [Subsingleton.elim k 0]
    exact h
  · left
    funext k
    rw [Subsingleton.elim k 0]
    exact h

lemma latch_on (q : ℝ) : latchMech q 0 slState = 1 := by
  simp [latchMech, slState]

lemma latch_off (q : ℝ) : latchMech q 0 offS = q := by
  simp [latchMech, offS]

lemma tpm_off (p : Fin 1 → St 1 → ℝ) (x : St 1) : tpmOf p x offS = 1 - p 0 x := by
  unfold tpmOf
  rw [Fin.prod_univ_one]
  simp [offS]

/-! ### Identical lives -/

lemma step_on (p q : ℝ) (y : St 1) :
    tpmOf (latchMech p) slState y = tpmOf (latchMech q) slState y := by
  rcases St1_cases y with hy | hy
  · rw [hy, tpm_sl, tpm_sl, latch_on, latch_on]
  · rw [hy, tpm_off, tpm_off, latch_on, latch_on]

lemma step_off (p : ℝ) : tpmOf (latchMech p) slState offS = 0 := by
  rw [tpm_off, latch_on, sub_self]

lemma path_same (p q : ℝ) (x : ℕ → St 1) (h0 : x 0 = slState) (T : ℕ) :
    (∏ k ∈ Finset.range T, tpmOf (latchMech p) (x k) (x (k + 1))
      = ∏ k ∈ Finset.range T, tpmOf (latchMech q) (x k) (x (k + 1))) ∧
    (x T = slState ∨
      ∏ k ∈ Finset.range T, tpmOf (latchMech p) (x k) (x (k + 1)) = 0) := by
  induction T with
  | zero => exact ⟨by simp, Or.inl h0⟩
  | succ T ih =>
    obtain ⟨he, hor⟩ := ih
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    rcases hor with hT | hz
    · rw [← he, hT]
      refine ⟨by rw [step_on p q], ?_⟩
      rcases St1_cases (x (T + 1)) with hy | hy
      · exact Or.inl hy
      · right
        rw [hy, step_off, mul_zero]
    · rw [← he, hz]
      exact ⟨by rw [zero_mul, zero_mul], Or.inr (zero_mul _)⟩

lemma life_latch (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (T : ℕ) (h : ℕ → ℕ → Bool) :
    life (latch r h0 h1) T h =
      if (fun i : Fin 1 => h 0 (i : ℕ)) = slState then
        ∏ k ∈ Finset.range T,
          tpmOf (latchMech r) (fun i : Fin 1 => h k (i : ℕ))
            (fun i : Fin 1 => h (k + 1) (i : ℕ))
      else 0 := rfl

lemma life_same (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    life (latch p hp0 hp1) = life (latch q hq0 hq1) := by
  funext T h
  rw [life_latch p hp0 hp1, life_latch q hq0 hq1]
  by_cases hs : (fun i : Fin 1 => h 0 (i : ℕ)) = slState
  · rw [if_pos hs, if_pos hs]
    exact (path_same p q (fun k => fun i : Fin 1 => h k (i : ℕ)) hs T).1
  · rw [if_neg hs, if_neg hs]

/-! ### Integrated information of the latch -/

lemma cut_latch (q : ℝ) (x : St 1) :
    cutMech (latchMech q) Finset.univ 0 x = (1 + q) / 2 := by
  have h1 : ¬ ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty := by simp
  first
  | (have h2 : (0 : Fin 1) ∈ (if ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty
        then (Finset.univ : Finset (Fin 1))ᶜ else Finset.univ) := by
       rw [if_neg h1]; exact Finset.mem_univ _
     have h3 : ∀ z : St 1,
         (if (∀ k, k ∉ (Finset.univ : Finset (Fin 1)) → z k = x k)
           then latchMech q 0 z else 0) = latchMech q 0 z :=
       fun z => if_pos (fun k hk => absurd (Finset.mem_univ k) hk)
     rw [cutMech, if_pos h2, Finset.sum_congr rfl (fun z _ => h3 z), latch_sum]
     simp
     done)
  | (simp [cutMech, h1, latch_sum]; done)
  | (norm_num [cutMech, h1, latch_sum]; done)
  | (simp only [cutMech, h1, if_false, Finset.mem_univ, not_true_eq_false,
       IsEmpty.forall_iff, implies_true, if_true, latch_sum, Finset.card_univ,
       Fintype.card_fin, pow_one]
     done)

lemma idiff_eq_of (P Q : St 1 → ℝ)
    (h : P offS * Real.log (P offS / Q offS)
      ≤ P slState * Real.log (P slState / Q slState)) :
    idiff P Q = P slState * Real.log (P slState / Q slState) := by
  apply le_antisymm
  · unfold idiff
    haveI : Nonempty (St 1) := ⟨slState⟩
    refine ciSup_le (fun x => ?_)
    rcases St1_cases x with hx | hx
    · exact le_of_eq (by rw [hx])
    · exact le_trans (le_of_eq (by rw [hx])) h
  · exact idiff_ge P Q slState

lemma log_part_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    0 < Real.log (2 / (1 + q)) := by
  have hpos : (0 : ℝ) < 1 + q := by linarith
  apply Real.log_pos
  rw [lt_div_iff₀ hpos]
  linarith

lemma effect_latch {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    idiff (effectRep (latchMech q) slState)
      (effectRep (cutMech (latchMech q) Finset.univ) slState)
      = Real.log (2 / (1 + q)) := by
  have a1 : effectRep (latchMech q) slState slState = 1 := by
    unfold effectRep
    rw [tpm_sl, latch_on]
  have a2 : effectRep (latchMech q) slState offS = 0 := by
    unfold effectRep
    exact step_off q
  have a3 : effectRep (cutMech (latchMech q) Finset.univ) slState slState
      = (1 + q) / 2 := by
    unfold effectRep
    rw [tpm_sl, cut_latch]
  have e : (1 : ℝ) / ((1 + q) / 2) = 2 / (1 + q) := one_div_div _ _
  have hL := (log_part_pos h0 h1).le
  have hle : effectRep (latchMech q) slState offS *
        Real.log (effectRep (latchMech q) slState offS /
          effectRep (cutMech (latchMech q) Finset.univ) slState offS)
      ≤ effectRep (latchMech q) slState slState *
        Real.log (effectRep (latchMech q) slState slState /
          effectRep (cutMech (latchMech q) Finset.univ) slState slState) := by
    rw [a1, a2, a3, e, zero_mul, one_mul]
    exact hL
  rw [idiff_eq_of _ _ hle, a1, a3, e, one_mul]

lemma cause_intact (q : ℝ) (x : St 1) :
    causeRep (latchMech q) slState x = latchMech q 0 x / (1 + q) := by
  unfold causeRep
  simp only [tpm_sl, latch_sum]

lemma cause_cut {q : ℝ} (h0 : 0 ≤ q) (x : St 1) :
    causeRep (cutMech (latchMech q) Finset.univ) slState x = 1 / 2 := by
  have hne : (1 + q) / 2 + (1 + q) / 2 ≠ 0 := by
    have : (0 : ℝ) < (1 + q) / 2 + (1 + q) / 2 := by linarith
    exact this.ne'
  have hs : ∑ a : St 1, tpmOf (cutMech (latchMech q) Finset.univ) a slState
      = (1 + q) / 2 + (1 + q) / 2 := by
    rw [sum_St1, tpm_sl, tpm_sl, cut_latch, cut_latch]
  unfold causeRep
  rw [hs, tpm_sl, cut_latch, div_eq_iff hne]
  ring

/-- The amount of integrated information of the latch. -/
def felt (q : ℝ) : ℝ := 1 / (1 + q) * Real.log (2 / (1 + q))

lemma cause_latch {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    idiff (causeRep (latchMech q) slState)
      (causeRep (cutMech (latchMech q) Finset.univ) slState) = felt q := by
  have hpos : (0 : ℝ) < 1 + q := by linarith
  have a1 : causeRep (latchMech q) slState slState = 1 / (1 + q) := by
    rw [cause_intact, latch_on]
  have a2 : causeRep (latchMech q) slState offS = q / (1 + q) := by
    rw [cause_intact, latch_off]
  have a3 := cause_cut h0 slState
  have a4 := cause_cut h0 offS
  have e : (1 : ℝ) / (1 + q) / (1 / 2) = 2 / (1 + q) := by ring
  have e' : q / (1 + q) / (1 / 2) = 2 * q / (1 + q) := by ring
  have hq : 0 ≤ q / (1 + q) := div_nonneg h0 hpos.le
  have hle1 : 2 * q / (1 + q) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have hnn : 0 ≤ 2 * q / (1 + q) := div_nonneg (by linarith) hpos.le
  have hoff : q / (1 + q) * Real.log (2 * q / (1 + q)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq (Real.log_nonpos hnn hle1)
  have hon : 0 ≤ 1 / (1 + q) * Real.log (2 / (1 + q)) :=
    mul_nonneg (div_nonneg zero_le_one hpos.le) (log_part_pos h0 h1).le
  have hle : causeRep (latchMech q) slState offS *
        Real.log (causeRep (latchMech q) slState offS /
          causeRep (cutMech (latchMech q) Finset.univ) slState offS)
      ≤ causeRep (latchMech q) slState slState *
        Real.log (causeRep (latchMech q) slState slState /
          causeRep (cutMech (latchMech q) Finset.univ) slState slState) := by
    rw [a1, a2, a3, a4, e, e']
    exact le_trans hoff hon
  rw [idiff_eq_of _ _ hle, a1, a3, e]
  rfl

lemma bigPhi_single (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    bigPhi (latch q h0 h1)
      = phiCut (latch q h0 h1) (Finset.univ : Finset (Fin 1)) := by
  unfold bigPhi
  haveI : Nonempty {M : Finset (Fin (latch q h0 h1).n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ (latch q h0 h1).n = 1)} :=
    ⟨⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩⟩
  have hall : ∀ M : {M : Finset (Fin (latch q h0 h1).n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ (latch q h0 h1).n = 1)},
      phiCut (latch q h0 h1) M.1
        = phiCut (latch q h0 h1) (Finset.univ : Finset (Fin 1)) := by
    intro M
    obtain ⟨M, ⟨j, hj⟩, _⟩ := M
    have hM : M = Finset.univ := by
      ext k
      constructor
      · intro _
        exact Finset.mem_univ _
      · intro _
        have e : j = k := Subsingleton.elim (α := Fin 1) j k
        rw [← e]
        exact hj
    subst hM
    rfl
  exact (iInf_congr hall).trans ciInf_const

lemma bigPhi_latch {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    bigPhi (latch q h0 h1.le) = felt q := by
  have hpos : (0 : ℝ) < 1 + q := by linarith
  have hcut : phiCut (latch q h0 h1.le) (Finset.univ : Finset (Fin 1))
      = min (idiff (causeRep (latchMech q) slState)
              (causeRep (cutMech (latchMech q) Finset.univ) slState))
            (idiff (effectRep (latchMech q) slState)
              (effectRep (cutMech (latchMech q) Finset.univ) slState)) := rfl
  rw [bigPhi_single, hcut, cause_latch h0 h1, effect_latch h0 h1]
  apply min_eq_left
  have hle : 1 / (1 + q) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  unfold felt
  exact mul_le_of_le_one_left (log_part_pos h0 h1).le hle

/-! ### The amount of experience determines the unrealised probability -/

lemma felt_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < felt q := by
  have hpos : (0 : ℝ) < 1 + q := by linarith
  unfold felt
  exact mul_pos (div_pos one_pos hpos) (log_part_pos h0 h1)

lemma felt_anti {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q < 1) :
    felt q < felt p := by
  have hp : (0 : ℝ) < 1 + p := by linarith
  have hq : (0 : ℝ) < 1 + q := by linarith
  have hq0 : 0 ≤ q := by linarith
  have a : 1 / (1 + q) < 1 / (1 + p) :=
    one_div_lt_one_div_of_lt hp (by linarith)
  have ep : 2 / (1 + p) = 2 * (1 / (1 + p)) := by ring
  have eq' : 2 / (1 + q) = 2 * (1 / (1 + q)) := by ring
  have b : 2 / (1 + q) < 2 / (1 + p) := by
    rw [ep, eq']
    linarith
  have c : Real.log (2 / (1 + q)) < Real.log (2 / (1 + p)) :=
    Real.log_lt_log (div_pos two_pos hq) b
  unfold felt
  exact mul_lt_mul'' a c (div_pos one_pos hq).le (log_part_pos hq0 hq1).le

lemma felt_inj {p q : ℝ} (hp : 0 ≤ p ∧ p < 1) (hq : 0 ≤ q ∧ q < 1)
    (h : felt p = felt q) : p = q := by
  rcases lt_trichotomy p q with hlt | heq | hgt
  · have := felt_anti hp.1 hlt hq.2
    linarith
  · exact heq
  · have := felt_anti hq.1 hgt hp.2
    linarith

/-- The decoding rule: from an amount of experience to the unrealised probability. -/
def decode (r : ℝ) : ℝ :=
  if h : ∃ q : ℝ, (0 ≤ q ∧ q < 1) ∧ felt q = r then h.choose else 0

lemma decode_felt {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : decode (felt q) = q := by
  have hex : ∃ q' : ℝ, (0 ≤ q' ∧ q' < 1) ∧ felt q' = felt q := ⟨q, ⟨h0, h1⟩, rfl⟩
  unfold decode
  rw [dif_pos hex]
  exact felt_inj hex.choose_spec.1 ⟨h0, h1⟩ hex.choose_spec.2

/-! ### The hypothesis enters -/

lemma latch_facts (w : World) (hw : Hypothesis w) (i : ℕ) (q : ℝ)
    (h : IsLatch (w.sys i) q) : w.conscious i ∧ w.quantity i = felt q := by
  obtain ⟨h0, h1, hS⟩ := h
  have hphi : bigPhi (w.sys i) = felt q := by
    rw [hS]
    exact bigPhi_latch h0 h1
  have hpos : 0 < bigPhi (w.sys i) := by
    rw [hphi]
    exact felt_pos h0 h1
  unfold Hypothesis at hw
  obtain ⟨hc, hq, _⟩ := hw i hpos
  exact ⟨hc, hq.trans hphi⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Result
  refine ⟨⟨decode, ?_⟩, ?_⟩
  · intro i q hL
    obtain ⟨hc, hq⟩ := latch_facts w hw i q hL
    obtain ⟨h0, h1, _⟩ := hL
    refine ⟨hc, ?_⟩
    rw [hq]
    exact decode_felt h0 h1
  · intro i j p q hi hj hpq
    have qi := (latch_facts w hw i p hi).2
    have qj := (latch_facts w hw j q hj).2
    obtain ⟨hp0, hp1, hSi⟩ := hi
    obtain ⟨hq0, hq1, hSj⟩ := hj
    have hlt : w.quantity j < w.quantity i := by
      rw [qi, qj]
      exact felt_anti hp0 hpq hq1
    have hl : life (w.sys i) = life (w.sys j) := by
      rw [hSi, hSj]
      exact life_same p q hp0 hp1.le hq0 hq1.le
    refine ⟨hlt, hl, ?_⟩
    rintro E ⟨ha, hb⟩
    rw [hl] at ha
    exact hlt.ne' (ha.symm.trans hb)

/-! ### The hypothesis is needed -/

lemma half_nonneg' : (0 : ℝ) ≤ 1 / 2 := by norm_num

lemma half_lt_one' : (1 / 2 : ℝ) < 1 := by norm_num

/-- Two latches with different unrealised probabilities, and no experience anywhere. -/
def wBad : World where
  sys := fun i => match i with
    | 0 => latch 0 (le_refl 0) (zero_lt_one' ℝ).le
    | _ + 1 => latch (1 / 2) half_nonneg' half_lt_one'.le
  conscious := fun _ => False
  quantity := fun _ => 0
  quality := fun _ _ => 0

lemma bad0 : IsLatch (wBad.sys 0) 0 := ⟨le_refl 0, zero_lt_one' ℝ, rfl⟩

lemma bad1 : IsLatch (wBad.sys 1) (1 / 2) := ⟨half_nonneg', half_lt_one', rfl⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wBad, fun h => ?_⟩
  unfold Result at h
  obtain ⟨_, h2⟩ := h
  have h3 := (h2 0 1 0 (1 / 2) bad0 bad1 (by norm_num)).1
  have h4 : (0 : ℝ) < 0 := h3
  exact lt_irrefl _ h4
