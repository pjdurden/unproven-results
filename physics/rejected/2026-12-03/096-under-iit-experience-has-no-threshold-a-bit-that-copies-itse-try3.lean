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
/-- A noisy self-copying bit: it stays ON with probability `p`, and turns ON from
OFF with probability `1 - p`. -/
def nzMech (p : ℝ) (_i : Fin 1) (x : St 1) : ℝ := if x 0 then p else 1 - p

lemma nz_sum (p : ℝ) : ∑ z : St 1, nzMech p 0 z = 1 := by
  rw [sum_St1]
  first
  | (simp [nzMech]; done)
  | (simp [nzMech]; ring)

lemma nz_nonneg (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (i : Fin 1) (x : St 1) :
    0 ≤ nzMech p i x := by
  unfold nzMech; split_ifs <;> linarith [hp.1, hp.2]

lemma nz_le_one (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (i : Fin 1) (x : St 1) :
    nzMech p i x ≤ 1 := by
  unfold nzMech; split_ifs <;> linarith [hp.1, hp.2]

lemma nz_reach (p : ℝ) : 0 < ∑ a : St 1, tpmOf (nzMech p) a slState := by
  simp only [tpm_sl, nz_sum]
  norm_num

/-- The noisy self-copying bit with fidelity `p`, currently ON. -/
abbrev noisySys (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : PhysSystem :=
  { n := 1
    mech := nzMech p
    mech_nonneg := nz_nonneg p hp
    mech_le_one := nz_le_one p hp
    state := slState
    reachable := nz_reach p }

/-- No threshold for experience: every self-copying bit with fidelity above chance
is conscious, and its quantity of experience lies between `p log 2p` and `2p - 1`,
so it shrinks to zero as the fidelity approaches a fair coin. -/
def Result (w : World) : Prop :=
  ∀ (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1), 1 / 2 < p → ∀ i : ℕ, w.sys i = noisySys p hp →
    w.conscious i ∧ 0 < w.quantity i ∧
    p * Real.log (2 * p) ≤ w.quantity i ∧ w.quantity i ≤ 2 * p - 1

-- @@ Proof
lemma cut_nz (p : ℝ) (x : St 1) : cutMech (nzMech p) Finset.univ 0 x = 1 / 2 := by
  have h1 : ¬ ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty := by simp
  first
  | (simp [cutMech, h1, nz_sum]; done)
  | (norm_num [cutMech, h1, nz_sum]; done)
  | (have h2 : (0 : Fin 1) ∈ (if ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty
        then (Finset.univ : Finset (Fin 1))ᶜ else Finset.univ) := by
       rw [if_neg h1]; exact Finset.mem_univ _
     have h3 : ∀ z : St 1,
         (if (∀ k, k ∉ (Finset.univ : Finset (Fin 1)) → z k = x k)
           then nzMech p 0 z else 0) = nzMech p 0 z :=
       fun z => if_pos (fun k hk => absurd (Finset.mem_univ k) hk)
     rw [cutMech, if_pos h2, Finset.sum_congr rfl (fun z _ => h3 z), nz_sum]
     norm_num)

lemma tpm_from (q : Fin 1 → St 1 → ℝ) (x : St 1) :
    tpmOf q slState x = if x 0 then q 0 slState else 1 - q 0 slState := by
  unfold tpmOf
  simp only [Fin.prod_univ_one]

lemma Cn (p : ℝ) : causeRep (nzMech p) slState slState = p := by
  unfold causeRep
  simp only [tpm_sl, nz_sum]
  simp [nzMech, slState]

lemma Cn' (p : ℝ) : causeRep (cutMech (nzMech p) Finset.univ) slState slState = 1 / 2 := by
  unfold causeRep
  simp only [tpm_sl, cut_nz, sum_St1]
  norm_num

lemma En (p : ℝ) : effectRep (nzMech p) slState slState = p := by
  unfold effectRep
  rw [tpm_sl]
  simp [nzMech, slState]

lemma En' (p : ℝ) : effectRep (cutMech (nzMech p) Finset.univ) slState slState = 1 / 2 := by
  unfold effectRep
  rw [tpm_sl, cut_nz]

lemma phiCut_nz_lower (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    p * Real.log (2 * p) ≤ phiCut (noisySys p hp) Finset.univ := by
  have key : ∀ P Q : St 1 → ℝ, P slState = p → Q slState = 1 / 2 →
      p * Real.log (2 * p) ≤ idiff P Q := by
    intro P Q hP hQ
    have h := idiff_ge P Q slState
    rw [hP, hQ] at h
    have e : p / (1 / 2) = 2 * p := by ring
    rw [e] at h
    exact h
  unfold phiCut
  exact le_min (key _ _ (Cn p) (Cn' p)) (key _ _ (En p) (En' p))

lemma bigPhi_nz_lower (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    p * Real.log (2 * p) ≤ bigPhi (noisySys p hp) := by
  unfold bigPhi
  have : Nonempty {M : Finset (Fin (noisySys p hp).n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ (noisySys p hp).n = 1)} :=
    ⟨⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩⟩
  refine le_ciInf (fun M => ?_)
  obtain ⟨M, ⟨j, hj⟩, _⟩ := M
  have hM : M = Finset.univ := by
    ext k
    simp only [Finset.mem_univ, iff_true]
    rw [Subsingleton.elim (α := Fin 1) k j]
    exact hj
  subst hM
  exact phiCut_nz_lower p hp

lemma xlogx_bound (a : ℝ) (ha : 0 ≤ a) :
    a * Real.log (a / (1 / 2)) ≤ a * (2 * a - 1) := by
  rcases ha.eq_or_lt with h | h
  · subst h
    simp
  · refine mul_le_mul_of_nonneg_left ?_ ha
    have hl := Real.log_le_sub_one_of_pos (div_pos h (by norm_num : (0:ℝ) < 1 / 2))
    have e : a / (1 / 2) - 1 = 2 * a - 1 := by ring
    linarith

lemma eff_upper (p : ℝ) (hp1 : 1 / 2 < p) (hp2 : p ≤ 1) :
    idiff (effectRep (nzMech p) slState)
      (effectRep (cutMech (nzMech p) Finset.univ) slState) ≤ 2 * p - 1 := by
  have hn : nzMech p 0 slState = p := by simp [nzMech, slState]
  unfold idiff
  apply ciSup_le
  intro x
  simp only [effectRep, tpm_from, cut_nz, hn]
  have hm : 0 ≤ (1 - p) * (2 * p - 1) :=
    mul_nonneg (sub_nonneg.2 hp2) (by linarith)
  split_ifs with hx
  · have h := xlogx_bound p (by linarith)
    nlinarith [h, hm]
  · have e : (1:ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [e]
    have h := xlogx_bound (1 - p) (by linarith)
    nlinarith [h, hm]

lemma bigPhi_nz_upper (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hp1 : 1 / 2 < p) :
    bigPhi (noisySys p hp) ≤ 2 * p - 1 := by
  have h1 : bigPhi (noisySys p hp) ≤ phiCut (noisySys p hp) Finset.univ := by
    unfold bigPhi
    exact ciInf_le
      (Set.finite_range (fun M : {M : Finset (Fin (noisySys p hp).n) //
          M.Nonempty ∧ (Mᶜ.Nonempty ∨ (noisySys p hp).n = 1)} =>
          phiCut (noisySys p hp) M.1)).bddBelow
      ⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩
  have h2 : phiCut (noisySys p hp) Finset.univ ≤ 2 * p - 1 := by
    unfold phiCut
    exact le_trans (min_le_right _ _) (eff_upper p hp1 hp.2)
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH p hp hp1 i hi
  have hlow := bigPhi_nz_lower p hp
  have hup := bigPhi_nz_upper p hp hp1
  have hpos : 0 < p * Real.log (2 * p) :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hphi : 0 < bigPhi (w.sys i) := by
    rw [hi]; linarith
  obtain ⟨hc, hq, _⟩ := hH i hphi
  rw [hi] at hq
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [hq]; linarith
  · rw [hq]; exact hlow
  · rw [hq]; exact hup

lemma hp34 : (3 / 4 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨⟨fun _ => noisySys (3 / 4) hp34, fun _ => False, fun _ => 0, fun _ _ => 0⟩,
    fun h => ?_⟩
  exact (h (3 / 4) hp34 (by norm_num) 0 rfl).1
