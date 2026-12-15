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

/-- Each element `i` copies the present state of element `σ i`. -/
def copyMech {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : St n) : ℝ :=
  if x (σ i) = true then 1 else 0

/-- One time step of the copying dynamics. -/
def tick {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : St n) : St n := fun i => x (σ i)

/-- The wiring `σ` is one closed loop through all elements, and there is at least one
element. -/
structure SingleLoop {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop where
  pos : 0 < n
  conn : ∀ a b : Fin n, ∃ k : ℕ, (⇑σ)^[k] a = b

/-- `tick` is the actual dynamics: the next state is `tick σ x` with probability one. -/
lemma tpm_tick {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : St n) :
    tpmOf (copyMech σ) x (tick σ x) = 1 := by
  unfold tpmOf
  refine Finset.prod_eq_one (fun i _ => ?_)
  cases h : x (σ i) <;> simp [tick, copyMech, h]

lemma copy_nonneg {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : St n) :
    0 ≤ copyMech σ i x := by
  unfold copyMech; split_ifs <;> norm_num

lemma copy_le_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : St n) :
    copyMech σ i x ≤ 1 := by
  unfold copyMech; split_ifs <;> norm_num

lemma tpm_copy_nonneg {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : St n) :
    0 ≤ tpmOf (copyMech σ) x y := by
  unfold tpmOf
  refine Finset.prod_nonneg (fun i _ => ?_)
  have h0 := copy_nonneg σ i x
  have h1 := copy_le_one σ i x
  split_ifs
  · exact h0
  · linarith

lemma tick_surj {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) :
    ∃ a : St n, tick σ a = s := by
  refine ⟨fun i => s (σ.symm i), ?_⟩
  funext i
  simp [tick]

lemma loop_reach {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) :
    0 < ∑ a : St n, tpmOf (copyMech σ) a s := by
  obtain ⟨a, ha⟩ := tick_surj σ s
  have h2 := tpm_tick σ a
  rw [ha] at h2
  exact Finset.sum_pos' (fun b _ => tpm_copy_nonneg σ b s)
    ⟨a, Finset.mem_univ _, lt_of_lt_of_eq zero_lt_one h2.symm⟩

/-- The physical system of copying elements with wiring `σ`, in state `s`. -/
abbrev loopSys {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) : PhysSystem :=
  { n := n
    mech := copyMech σ
    mech_nonneg := copy_nonneg σ
    mech_le_one := copy_le_one σ
    state := s
    reachable := loop_reach σ s }

/-- For a closed loop of copying elements of any size, in any state: at the start and
after `t` ticks it has experience, of quantity exactly `log 2`, and of the same quality.
Yet if the pattern is not uniform, the physical state changes at every tick. -/
def Result (w : World) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : St n), SingleLoop σ →
    ∀ (t i j : ℕ), w.sys i = loopSys σ s → w.sys j = loopSys σ ((tick σ)^[t] s) →
      w.conscious i ∧ w.conscious j ∧
      w.quantity i = Real.log 2 ∧ w.quantity j = Real.log 2 ∧
      w.quality j = w.quality i ∧
      ((∃ a b, s a ≠ s b) → (tick σ)^[t + 1] s ≠ (tick σ)^[t] s)

-- @@ Proof
open Classical

/-! Sums over states of products over elements -/

lemma sum_prod {n : ℕ} (f : Fin n → Bool → ℝ) :
    ∑ z : St n, ∏ k, f k (z k) = ∏ k, (f k true + f k false) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm.trans (Finset.prod_congr rfl (fun k _ => Fintype.sum_bool (f k)))

lemma prod_two {n : ℕ} (M : Finset (Fin n)) :
    ∏ k, (if k ∈ M then (2 : ℝ) else 1) = 2 ^ M.card := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma prod_pt {n : ℕ} (a : Fin n) (c : ℝ) :
    ∏ k, (if k = a then c else 1) = c := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro k _ hk
    exact if_neg hk
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A finite product of reals in `[0, 1]` is at most one. -/
lemma prod_unit_le {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hp : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i _ => h0 i)
    have hm := mul_le_mul_of_nonneg_right (h1 a) hp
    linarith

/-! Step 1: the effect of a cut on a copying element -/

def wt {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n) (x : St n)
    (k : Fin n) (b : Bool) : ℝ :=
  (if k ∈ M ∨ b = x k then (1 : ℝ) else 0) *
    (if k = σ i then (if b = true then (1 : ℝ) else 0) else 1)

lemma wt_prod {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n)
    (x z : St n) :
    (if (∀ k, k ∉ M → z k = x k) then copyMech σ i z else 0)
      = ∏ k, wt σ M i x k (z k) := by
  have h2 : ∏ k, (if k = σ i then (if z k = true then (1 : ℝ) else 0) else 1)
      = copyMech σ i z := by
    rw [Finset.prod_eq_single (σ i)]
    · simp [copyMech]
    · intro k _ hk
      exact if_neg hk
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold wt
  rw [Finset.prod_mul_distrib, h2]
  by_cases h : ∀ k, k ∉ M → z k = x k
  · have h3 : ∏ k, (if k ∈ M ∨ z k = x k then (1 : ℝ) else 0) = 1 := by
      refine Finset.prod_eq_one (fun k _ => ?_)
      refine if_pos ?_
      by_cases hk : k ∈ M
      · exact Or.inl hk
      · exact Or.inr (h k hk)
    rw [if_pos h, h3, one_mul]
  · have h3 : ∏ k, (if k ∈ M ∨ z k = x k then (1 : ℝ) else 0) = 0 := by
      simp only [not_forall] at h
      obtain ⟨k, hk, hne⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      refine if_neg ?_
      rintro (h | h)
      · exact hk h
      · exact hne h
    rw [if_neg h, h3, zero_mul]

lemma wt_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n)
    (x : St n) (k : Fin n) :
    wt σ M i x k true + wt σ M i x k false
      = (if k ∈ M then (2 : ℝ) else 1) *
        (if k = σ i then (if σ i ∈ M then (1 / 2 : ℝ) else copyMech σ i x) else 1) := by
  by_cases hk : k = σ i
  · subst hk
    by_cases hm : σ i ∈ M
    · norm_num [wt, hm]
    · cases hx : x (σ i) <;> simp [wt, hm, copyMech, hx]
  · by_cases hm : k ∈ M
    · norm_num [wt, hm, hk]
    · cases hx : x k <;> simp [wt, hm, hk, hx]

lemma avg {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n)
    (x : St n) :
    (∑ z : St n, if (∀ k, k ∉ M → z k = x k) then copyMech σ i z else 0)
      = (2 : ℝ) ^ M.card * (if σ i ∈ M then (1 / 2 : ℝ) else copyMech σ i x) := by
  have h1 : (∑ z : St n, if (∀ k, k ∉ M → z k = x k) then copyMech σ i z else 0)
      = ∑ z : St n, ∏ k, wt σ M i x k (z k) :=
    Finset.sum_congr rfl (fun z _ => wt_prod σ M i x z)
  have h2 : ∏ k, (wt σ M i x k true + wt σ M i x k false)
      = ∏ k, ((if k ∈ M then (2 : ℝ) else 1) *
        (if k = σ i then (if σ i ∈ M then (1 / 2 : ℝ) else copyMech σ i x) else 1)) :=
    Finset.prod_congr rfl (fun k _ => wt_sum σ M i x k)
  rw [h1, sum_prod (wt σ M i x), h2, Finset.prod_mul_distrib, prod_two, prod_pt]

lemma cut_target {n : ℕ} (p : Fin n → St n → ℝ) (M : Finset (Fin n)) (i : Fin n)
    (x : St n) (h : Mᶜ.Nonempty → i ∉ M) :
    cutMech p M i x =
      (∑ z : St n, if (∀ k, k ∉ M → z k = x k) then p i z else 0)
        / (2 : ℝ) ^ M.card := by
  have hT : i ∈ (if Mᶜ.Nonempty then Mᶜ else M) := by
    by_cases hc : Mᶜ.Nonempty
    · rw [if_pos hc]
      exact Finset.mem_compl.mpr (h hc)
    · rw [if_neg hc]
      by_contra hi
      exact hc ⟨i, Finset.mem_compl.mpr hi⟩
  unfold cutMech
  exact if_pos hT

lemma cut_off {n : ℕ} (p : Fin n → St n → ℝ) (M : Finset (Fin n)) (i : Fin n)
    (x : St n) (h : ¬ (Mᶜ.Nonempty → i ∉ M)) : cutMech p M i x = p i x := by
  have hT : ¬ i ∈ (if Mᶜ.Nonempty then Mᶜ else M) := by
    intro hi
    apply h
    intro hc
    rw [if_pos hc] at hi
    exact Finset.mem_compl.mp hi
  unfold cutMech
  exact if_neg hT

/-- Element `i` loses its input under the cut `M`. -/
structure Hit {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n) :
    Prop where
  src : σ i ∈ M
  tgt : Mᶜ.Nonempty → i ∉ M

lemma cancel_pow (c : ℕ) (v : ℝ) : (2 : ℝ) ^ c * v / (2 : ℝ) ^ c = v := by
  have h2 : (2 : ℝ) ^ c ≠ 0 := by positivity
  exact mul_div_cancel_left₀ v h2

lemma cut_hit {n : ℕ} {σ : Equiv.Perm (Fin n)} {M : Finset (Fin n)} {i : Fin n}
    (h : Hit σ M i) (x : St n) : cutMech (copyMech σ) M i x = 1 / 2 := by
  rw [cut_target _ _ _ _ h.tgt, avg, if_pos h.src]
  exact cancel_pow _ _

lemma cut_miss {n : ℕ} {σ : Equiv.Perm (Fin n)} {M : Finset (Fin n)} {i : Fin n}
    (h : ¬ Hit σ M i) (x : St n) :
    cutMech (copyMech σ) M i x = copyMech σ i x := by
  by_cases t : (Mᶜ.Nonempty → i ∉ M)
  · have hm : σ i ∉ M := fun hm => h ⟨hm, t⟩
    rw [cut_target _ _ _ _ t, avg, if_neg hm]
    exact cancel_pow _ _
  · exact cut_off _ _ _ _ t

lemma cut_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cutMech (copyMech σ) ∅ = copyMech σ := by
  funext i x
  refine cut_miss ?_ x
  intro h
  have h1 := h.src
  simp at h1

/-! Step 2: every cut of a closed loop hits some element -/

lemma exists_hit {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : SingleLoop σ)
    (M : Finset (Fin n)) (hM : M.Nonempty) : ∃ i, Hit σ M i := by
  obtain ⟨m, hm⟩ := hM
  by_cases hc : Mᶜ.Nonempty
  · obtain ⟨b, hb⟩ := hc
    have hb' : b ∉ M := Finset.mem_compl.mp hb
    by_contra hno
    have step : ∀ i, i ∉ M → σ i ∉ M :=
      fun i hi hs => hno ⟨i, ⟨hs, fun _ => hi⟩⟩
    have all : ∀ k : ℕ, (⇑σ)^[k] b ∉ M := by
      intro k
      induction k with
      | zero => exact hb'
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact step _ ih
    obtain ⟨k, hk⟩ := hσ.conn b m
    have h := all k
    rw [hk] at h
    exact h hm
  · refine ⟨σ.symm m, ⟨?_, fun h => absurd h hc⟩⟩
    rw [Equiv.apply_symm_apply]
    exact hm

/-! Step 3: transition probabilities of the cut loop, and the lower bound -/

/-- Probability that element `i` outputs `c` when its source has value `b`. -/
def fac {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n)
    (b c : Bool) : ℝ :=
  if Hit σ M i then 1 / 2 else (if c = b then 1 else 0)

lemma fac_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n)
    (c : Bool) : fac σ M i true c + fac σ M i false c = 1 := by
  unfold fac
  by_cases h : Hit σ M i
  · simp only [if_pos h]
    norm_num
  · cases c <;> simp [h]

lemma tpm_cut {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (x y : St n) :
    tpmOf (cutMech (copyMech σ) M) x y = ∏ i, fac σ M i (x (σ i)) (y i) := by
  unfold tpmOf
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : Hit σ M i
  · rw [cut_hit h x]
    unfold fac
    rw [if_pos h]
    split_ifs <;> norm_num
  · rw [cut_miss h x]
    unfold fac copyMech
    rw [if_neg h]
    cases x (σ i) <;> cases y i <;> simp

lemma norm_cut {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (s : St n) :
    ∑ a : St n, tpmOf (cutMech (copyMech σ) M) a s = 1 := by
  have h : ∀ a : St n, tpmOf (cutMech (copyMech σ) M) a s
      = ∏ k, fac σ M (σ.symm k) (a k) (s (σ.symm k)) := by
    intro a
    have e := Equiv.prod_comp σ
      (fun k => fac σ M (σ.symm k) (a k) (s (σ.symm k)))
    rw [tpm_cut]
    refine Eq.trans ?_ e
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl (fun a _ => h a)]
  refine (sum_prod (fun k b => fac σ M (σ.symm k) b (s (σ.symm k)))).trans ?_
  refine Finset.prod_eq_one (fun k _ => ?_)
  exact fac_sum σ M (σ.symm k) (s (σ.symm k))

lemma norm_copy {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) :
    ∑ a : St n, tpmOf (copyMech σ) a s = 1 := by
  have h := norm_cut σ ∅ s
  rwa [cut_empty] at h

/-- Weight of one element along the actual transition after the cut. -/
def hf {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n) : ℝ :=
  if Hit σ M i then 1 / 2 else 1

lemma hf_hit {n : ℕ} {σ : Equiv.Perm (Fin n)} {M : Finset (Fin n)} {i : Fin n}
    (h : Hit σ M i) : hf σ M i = 1 / 2 := by
  unfold hf
  exact if_pos h

lemma hf_miss {n : ℕ} {σ : Equiv.Perm (Fin n)} {M : Finset (Fin n)} {i : Fin n}
    (h : ¬ Hit σ M i) : hf σ M i = 1 := by
  unfold hf
  exact if_neg h

lemma hf_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n) :
    0 < hf σ M i := by
  unfold hf
  split_ifs <;> norm_num

lemma hf_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (i : Fin n) :
    hf σ M i ≤ 1 := by
  unfold hf
  split_ifs <;> norm_num

lemma diag {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) (x : St n) :
    tpmOf (cutMech (copyMech σ) M) x (tick σ x) = ∏ i, hf σ M i := by
  rw [tpm_cut]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : Hit σ M i <;> simp [fac, hf, tick, h]

lemma hf_prod_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Finset (Fin n)) :
    0 < ∏ i, hf σ M i :=
  Finset.prod_pos (fun i _ => hf_pos σ M i)

lemma hf_prod_le {n : ℕ} {σ : Equiv.Perm (Fin n)} {M : Finset (Fin n)} {i0 : Fin n}
    (h : Hit σ M i0) : ∏ i, hf σ M i ≤ 1 / 2 := by
  have e := Finset.mul_prod_erase Finset.univ (hf σ M) (Finset.mem_univ i0)
  have h1 : ∏ i ∈ Finset.univ.erase i0, hf σ M i ≤ 1 :=
    prod_unit_le _ (hf σ M) (fun i => (hf_pos σ M i).le) (fun i => hf_le σ M i)
  rw [hf_hit h] at e
  linarith

lemma loss_ge {n : ℕ} (P Q : St n → ℝ) (x : St n) (hP : P x = 1) (h0 : 0 < Q x)
    (h1 : Q x ≤ 1 / 2) : Real.log 2 ≤ idiff P Q := by
  have h := idiff_ge P Q x
  rw [hP, one_mul] at h
  refine le_trans ?_ h
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ h0]
  linarith

lemma phiCut_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) (M : Finset (Fin n))
    (hM : ∃ i, Hit σ M i) : Real.log 2 ≤ phiCut (loopSys σ s) M := by
  obtain ⟨i0, hi0⟩ := hM
  have p0 := hf_prod_pos σ M
  have p1 := hf_prod_le hi0
  obtain ⟨a, ha⟩ := tick_surj σ s
  have c1 : causeRep (copyMech σ) s a = 1 := by
    have h := tpm_tick σ a
    rw [ha] at h
    unfold causeRep
    rw [norm_copy, div_one]
    exact h
  have c2 : causeRep (cutMech (copyMech σ) M) s a = ∏ i, hf σ M i := by
    have h := diag σ M a
    rw [ha] at h
    unfold causeRep
    rw [norm_cut, div_one]
    exact h
  have e1 : effectRep (copyMech σ) s (tick σ s) = 1 := tpm_tick σ s
  have e2 : effectRep (cutMech (copyMech σ) M) s (tick σ s) = ∏ i, hf σ M i :=
    diag σ M s
  have hc : Real.log 2 ≤ idiff (causeRep (copyMech σ) s)
      (causeRep (cutMech (copyMech σ) M) s) :=
    loss_ge _ _ a c1 (lt_of_lt_of_eq p0 c2.symm) (le_of_eq_of_le c2 p1)
  have he : Real.log 2 ≤ idiff (effectRep (copyMech σ) s)
      (effectRep (cutMech (copyMech σ) M) s) :=
    loss_ge _ _ (tick σ s) e1 (lt_of_lt_of_eq p0 e2.symm) (le_of_eq_of_le e2 p1)
  unfold phiCut
  exact le_min hc he

/-! Step 4: the upper bound, from cutting the output of one element -/

lemma tpm_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) (s x : St n) (hx : x ≠ tick σ s) :
    tpmOf (copyMech σ) s x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ s (σ i) := hi
  unfold tpmOf
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  show (if x i = true then copyMech σ i s else 1 - copyMech σ i s) = 0
  unfold copyMech
  revert hi'
  cases s (σ i) <;> cases x i <;> simp

lemma prod_single {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : SingleLoop σ) (i0 : Fin n) :
    ∏ i, hf σ {σ i0} i = 1 / 2 := by
  obtain ⟨i1, h1⟩ := exists_hit hσ {σ i0} (Finset.singleton_nonempty _)
  have h2 : i1 = i0 := σ.injective (Finset.mem_singleton.mp h1.src)
  rw [h2] at h1
  rw [Finset.prod_eq_single i0]
  · exact hf_hit h1
  · intro k _ hk
    exact hf_miss (fun h => hk (σ.injective (Finset.mem_singleton.mp h.src)))
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma phiCut_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) (M : Finset (Fin n))
    (hM : ∏ i, hf σ M i = 1 / 2) : phiCut (loopSys σ s) M ≤ Real.log 2 := by
  have e1 : effectRep (copyMech σ) s (tick σ s) = 1 := tpm_tick σ s
  have e2 : effectRep (cutMech (copyMech σ) M) s (tick σ s) = 1 / 2 :=
    (diag σ M s).trans hM
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : idiff (effectRep (copyMech σ) s)
      (effectRep (cutMech (copyMech σ) M) s) ≤ Real.log 2 := by
    haveI : Nonempty (St n) := ⟨s⟩
    unfold idiff
    refine ciSup_le (fun x => ?_)
    by_cases hx : x = tick σ s
    · rw [hx, e1, e2]
      have e : (1 : ℝ) * Real.log (1 / (1 / 2)) = Real.log 2 := by norm_num
      exact le_of_eq e
    · have e0 : effectRep (copyMech σ) s x = 0 := tpm_ne σ s x hx
      rw [e0, zero_mul]
      exact hl.le
  unfold phiCut
  exact le_trans (min_le_right _ _) he

lemma adm_single {n : ℕ} (a : Fin n) :
    ({a} : Finset (Fin n)).Nonempty ∧
      ((({a} : Finset (Fin n))ᶜ).Nonempty ∨ n = 1) := by
  refine ⟨Finset.singleton_nonempty a, ?_⟩
  by_cases hc : (({a} : Finset (Fin n))ᶜ).Nonempty
  · exact Or.inl hc
  · right
    have hall : ∀ b : Fin n, b = a := by
      intro b
      by_contra hb
      exact hc ⟨b, Finset.mem_compl.mpr (fun h => hb (Finset.mem_singleton.mp h))⟩
    have hcard : Fintype.card (Fin n) = 1 := Fintype.card_eq_one_iff.mpr ⟨a, hall⟩
    simpa using hcard

lemma bigPhi_loop {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : SingleLoop σ) (s : St n) :
    bigPhi (loopSys σ s) = Real.log 2 := by
  have i0 : Fin n := ⟨0, hσ.pos⟩
  have adm := adm_single (σ i0)
  apply le_antisymm
  · have h1 : phiCut (loopSys σ s) ({σ i0} : Finset (Fin n)) ≤ Real.log 2 :=
      phiCut_le σ s _ (prod_single hσ i0)
    have h2 : bigPhi (loopSys σ s)
        ≤ phiCut (loopSys σ s) ({σ i0} : Finset (Fin n)) := by
      unfold bigPhi
      exact ciInf_le (Set.finite_range _).bddBelow
        (⟨({σ i0} : Finset (Fin n)), adm⟩ :
          {M : Finset (Fin (loopSys σ s).n) //
            M.Nonempty ∧ (Mᶜ.Nonempty ∨ (loopSys σ s).n = 1)})
    exact le_trans h2 h1
  · haveI : Nonempty {M : Finset (Fin (loopSys σ s).n) //
        M.Nonempty ∧ (Mᶜ.Nonempty ∨ (loopSys σ s).n = 1)} :=
      ⟨⟨({σ i0} : Finset (Fin n)), adm⟩⟩
    unfold bigPhi
    refine le_ciInf (fun M => ?_)
    exact phiCut_ge σ s M.1 (exists_hit hσ M.1 M.2.1)

/-! Step 5: the passage of time only permutes the elements -/

lemma shift_exists {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) (t : ℕ) :
    ∃ e : Equiv.Perm (Fin n),
      (∀ a, e.symm (σ (e a)) = σ a) ∧ (tick σ)^[t] s = s ∘ e.symm := by
  induction t with
  | zero => exact ⟨Equiv.refl _, fun a => rfl, rfl⟩
  | succ t ih =>
    obtain ⟨e, h1, h2⟩ := ih
    refine ⟨e.trans σ.symm, fun a => ?_, ?_⟩
    · show e.symm (σ (σ (σ.symm (e a)))) = σ a
      rw [Equiv.apply_symm_apply]
      exact h1 a
    · exact (Function.iterate_succ_apply' (tick σ) t s).trans
        (congrArg (tick σ) h2)

lemma iso_tick {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) (t : ℕ) :
    CausalIso (loopSys σ s) (loopSys σ ((tick σ)^[t] s)) := by
  obtain ⟨e, h1, h2⟩ := shift_exists σ s t
  have h3 : ∀ (i : Fin n) (x : St n),
      copyMech σ (e i) (x ∘ e.symm) = copyMech σ i x := by
    intro i x
    simp only [copyMech, Function.comp_apply, h1]
  exact ⟨e, h3, h2⟩

/-! Step 6: a pattern that is not uniform changes at every tick -/

lemma tick_ne {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : SingleLoop σ) (s : St n)
    (a b : Fin n) (hab : s a ≠ s b) : tick σ s ≠ s := by
  intro h
  have all : ∀ k : ℕ, s ((⇑σ)^[k] a) = s a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (congrFun h ((⇑σ)^[k] a)).trans ih
  obtain ⟨k, hk⟩ := hσ.conn a b
  have h2 := all k
  rw [hk] at h2
  exact hab h2.symm

lemma state_moves {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : SingleLoop σ) (s : St n)
    (hs : ∃ a b, s a ≠ s b) (t : ℕ) :
    (tick σ)^[t + 1] s ≠ (tick σ)^[t] s := by
  obtain ⟨e, _, h2⟩ := shift_exists σ s t
  obtain ⟨a, b, hab⟩ := hs
  rw [Function.iterate_succ_apply', h2]
  refine tick_ne hσ (s ∘ e.symm) (e a) (e b) ?_
  simpa using hab

/-! Step 7: the hypothesis turns these facts into facts about experience -/

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  unfold Result
  intro n σ s hσ t i j hi hj
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : bigPhi (w.sys i) = Real.log 2 := by
    rw [hi]
    exact bigPhi_loop hσ s
  have hpj : bigPhi (w.sys j) = Real.log 2 := by
    rw [hj]
    exact bigPhi_loop hσ _
  obtain ⟨ci, qi, ql⟩ := hw i (lt_of_lt_of_eq hl hpi.symm)
  obtain ⟨cj, qj, _⟩ := hw j (lt_of_lt_of_eq hl hpj.symm)
  have hiso : CausalIso (w.sys i) (w.sys j) := by
    rw [hi, hj]
    exact iso_tick σ s t
  exact ⟨ci, cj, qi.trans hpi, qj.trans hpj, ql j hiso,
    fun hs => state_moves hσ s hs t⟩

/-- A world of self-copying elements without any experience. -/
def wDead : World where
  sys := fun _ => loopSys (Equiv.refl (Fin 1)) (fun _ => true)
  conscious := fun _ => False
  quantity := fun _ => 0
  quality := fun _ _ => 0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wDead, fun h => ?_⟩
  unfold Result at h
  have hloop : SingleLoop (Equiv.refl (Fin 1)) :=
    ⟨Nat.one_pos, fun a b => ⟨0, Subsingleton.elim _ _⟩⟩
  exact (h 1 (Equiv.refl (Fin 1)) (fun _ => true) hloop 0 0 0 rfl rfl).1
