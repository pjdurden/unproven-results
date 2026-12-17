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
/-- Causal twins are phenomenal twins: if system `i` has positive integrated
information and system `j` is a relabelled copy of it, then `j` has experience,
of the same quantity and the same quality as `i`. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i

-- @@ Proof
open Classical

/-- Relabelling of global states along a relabelling of elements. -/
def stEquiv {n m : ℕ} (e : Fin n ≃ Fin m) : St n ≃ St m where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := by
    funext k
    first
    | (simp [Function.comp_def]; done)
    | (simp; done)
  right_inv y := by
    funext k
    first
    | (simp [Function.comp_def]; done)
    | (simp; done)

lemma stEquiv_apply {n m : ℕ} (e : Fin n ≃ Fin m) (x : St n) (k : Fin m) :
    stEquiv e x k = x (e.symm k) := rfl

lemma mem_map_symm {n m : ℕ} (e : Fin n ≃ Fin m) (M : Finset (Fin n)) (k : Fin m) :
    k ∈ M.map e.toEmbedding ↔ e.symm k ∈ M := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h
    simpa using ha
  · intro h
    exact Finset.mem_map.2 ⟨e.symm k, h, by simp⟩

lemma mem_map_e {n m : ℕ} (e : Fin n ≃ Fin m) (M : Finset (Fin n)) (i : Fin n) :
    e i ∈ M.map e.toEmbedding ↔ i ∈ M := by
  rw [mem_map_symm, Equiv.symm_apply_apply]

lemma map_ne {n m : ℕ} (e : Fin n ≃ Fin m) (M : Finset (Fin n)) :
    (M.map e.toEmbedding).Nonempty ↔ M.Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨e.symm k, (mem_map_symm e M k).1 hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨e k, (mem_map_e e M k).2 hk⟩

lemma compl_map_nonempty {n m : ℕ} (e : Fin n ≃ Fin m) (M : Finset (Fin n)) :
    (M.map e.toEmbedding)ᶜ.Nonempty ↔ Mᶜ.Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨e.symm k, ?_⟩
    rw [Finset.mem_compl] at hk ⊢
    intro h
    exact hk ((mem_map_symm e M k).2 h)
  · rintro ⟨k, hk⟩
    refine ⟨e k, ?_⟩
    rw [Finset.mem_compl] at hk ⊢
    rw [mem_map_e]
    exact hk

lemma tgt_map {n m : ℕ} (e : Fin n ≃ Fin m) (M : Finset (Fin n)) (i : Fin n) :
    (e i ∈ (if (M.map e.toEmbedding)ᶜ.Nonempty then (M.map e.toEmbedding)ᶜ
      else M.map e.toEmbedding)) ↔ (i ∈ (if Mᶜ.Nonempty then Mᶜ else M)) := by
  by_cases h : Mᶜ.Nonempty
  · rw [if_pos h, if_pos ((compl_map_nonempty e M).2 h), Finset.mem_compl,
      Finset.mem_compl, mem_map_e]
  · rw [if_neg h, if_neg (fun h' => h ((compl_map_nonempty e M).1 h')), mem_map_e]

lemma sum_relabel {n m : ℕ} (e : Fin n ≃ Fin m) (f : St m → ℝ) :
    ∑ a : St m, f a = ∑ a : St n, f (stEquiv e a) :=
  (Fintype.sum_equiv (stEquiv e) (fun a => f (stEquiv e a)) f (fun _ => rfl)).symm

lemma tpm_relabel {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin n → St n → ℝ)
    (q : Fin m → St m → ℝ) (hq : ∀ i x, q (e i) (stEquiv e x) = p i x) (x y : St n) :
    tpmOf q (stEquiv e x) (stEquiv e y) = tpmOf p x y := by
  unfold tpmOf
  refine (Fintype.prod_equiv e _ _ (fun i => ?_)).symm
  simp only [stEquiv_apply, Equiv.symm_apply_apply, hq]

lemma cause_relabel {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin n → St n → ℝ)
    (q : Fin m → St m → ℝ) (hq : ∀ i x, q (e i) (stEquiv e x) = p i x) (s x : St n) :
    causeRep q (stEquiv e s) (stEquiv e x) = causeRep p s x := by
  unfold causeRep
  rw [sum_relabel e]
  simp only [tpm_relabel e p q hq]

lemma effect_relabel {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin n → St n → ℝ)
    (q : Fin m → St m → ℝ) (hq : ∀ i x, q (e i) (stEquiv e x) = p i x) (s x : St n) :
    effectRep q (stEquiv e s) (stEquiv e x) = effectRep p s x := by
  unfold effectRep
  exact tpm_relabel e p q hq s x

lemma idiff_relabel {n m : ℕ} (e : Fin n ≃ Fin m) (P Q : St n → ℝ) (P' Q' : St m → ℝ)
    (hP : ∀ x, P' (stEquiv e x) = P x) (hQ : ∀ x, Q' (stEquiv e x) = Q x) :
    idiff P' Q' = idiff P Q := by
  unfold idiff
  apply le_antisymm
  · apply ciSup_le
    intro y
    have hy := le_ciSup
      (Set.finite_range (fun x : St n => P x * Real.log (P x / Q x))).bddAbove
      ((stEquiv e).symm y)
    have h1 : stEquiv e ((stEquiv e).symm y) = y := Equiv.apply_symm_apply _ _
    have h2 : P' y = P ((stEquiv e).symm y) := by rw [← hP, h1]
    have h3 : Q' y = Q ((stEquiv e).symm y) := by rw [← hQ, h1]
    show P' y * Real.log (P' y / Q' y) ≤ _
    rw [h2, h3]
    exact hy
  · apply ciSup_le
    intro x
    have hx := le_ciSup
      (Set.finite_range (fun y : St m => P' y * Real.log (P' y / Q' y))).bddAbove
      (stEquiv e x)
    show P x * Real.log (P x / Q x) ≤ _
    rw [← hP, ← hQ]
    exact hx

lemma cut_relabel {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin n → St n → ℝ)
    (q : Fin m → St m → ℝ) (hq : ∀ i x, q (e i) (stEquiv e x) = p i x)
    (M : Finset (Fin n)) (i : Fin n) (x : St n) :
    cutMech q (M.map e.toEmbedding) (e i) (stEquiv e x) = cutMech p M i x := by
  unfold cutMech
  by_cases hi : i ∈ (if Mᶜ.Nonempty then Mᶜ else M)
  · rw [if_pos hi, if_pos ((tgt_map e M i).2 hi), Finset.card_map]
    congr 1
    refine (Fintype.sum_equiv (stEquiv e) _ _ (fun z => ?_)).symm
    have hiff : (∀ k, k ∉ M.map e.toEmbedding → stEquiv e z k = stEquiv e x k) ↔
        (∀ k, k ∉ M → z k = x k) := by
      constructor
      · intro h k hk
        have h1 := h (e k) (fun hm => hk ((mem_map_e e M k).1 hm))
        simp only [stEquiv_apply, Equiv.symm_apply_apply] at h1
        exact h1
      · intro h k hk
        simp only [stEquiv_apply]
        apply h
        intro h'
        exact hk ((mem_map_symm e M k).2 h')
    rw [hq]
    by_cases hz : ∀ k, k ∉ M → z k = x k
    · rw [if_pos hz, if_pos (hiff.2 hz)]
    · rw [if_neg hz, if_neg (fun h' => hz (hiff.1 h'))]
  · rw [if_neg hi, if_neg (fun h' => hi ((tgt_map e M i).1 h')), hq]

lemma phiCut_iso (S T : PhysSystem) (e : Fin S.n ≃ Fin T.n)
    (hm : ∀ i x, T.mech (e i) (stEquiv e x) = S.mech i x)
    (hs : T.state = stEquiv e S.state) (M : Finset (Fin S.n)) :
    phiCut T (M.map e.toEmbedding) = phiCut S M := by
  have hc : ∀ i x, cutMech T.mech (M.map e.toEmbedding) (e i) (stEquiv e x)
      = cutMech S.mech M i x :=
    fun i x => cut_relabel e S.mech T.mech hm M i x
  unfold phiCut
  rw [hs]
  rw [idiff_relabel e (causeRep S.mech S.state) (causeRep (cutMech S.mech M) S.state)
        (causeRep T.mech (stEquiv e S.state))
        (causeRep (cutMech T.mech (M.map e.toEmbedding)) (stEquiv e S.state))
        (fun x => cause_relabel e S.mech T.mech hm S.state x)
        (fun x => cause_relabel e (cutMech S.mech M) (cutMech T.mech (M.map e.toEmbedding))
          hc S.state x),
      idiff_relabel e (effectRep S.mech S.state) (effectRep (cutMech S.mech M) S.state)
        (effectRep T.mech (stEquiv e S.state))
        (effectRep (cutMech T.mech (M.map e.toEmbedding)) (stEquiv e S.state))
        (fun x => effect_relabel e S.mech T.mech hm S.state x)
        (fun x => effect_relabel e (cutMech S.mech M) (cutMech T.mech (M.map e.toEmbedding))
          hc S.state x)]

/-- Integrated information is invariant under relabelling of elements. -/
lemma bigPhi_iso (S T : PhysSystem) (h : CausalIso S T) : bigPhi T = bigPhi S := by
  obtain ⟨e, hm, hs⟩ := h
  have hm' : ∀ i x, T.mech (e i) (stEquiv e x) = S.mech i x := fun i x => hm i x
  have hs' : T.state = stEquiv e S.state := hs
  have hn : S.n = T.n := by
    first
    | (simpa using Fintype.card_congr e)
    | exact Fin.equiv_iff_eq.1 ⟨e⟩
  let E : {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} ≃
      {M : Finset (Fin T.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ T.n = 1)} :=
    Equiv.subtypeEquiv (Equiv.finsetCongr e) (fun M => by
      change M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1) ↔
        (M.map e.toEmbedding).Nonempty ∧ ((M.map e.toEmbedding)ᶜ.Nonempty ∨ T.n = 1)
      rw [map_ne, compl_map_nonempty]
      exact and_congr Iff.rfl (or_congr Iff.rfl (by rw [hn])))
  have key : ∀ M, phiCut T (E M).1 = phiCut S M.1 :=
    fun M => phiCut_iso S T e hm' hs' M.1
  have hr : Set.range (fun M' : {M : Finset (Fin T.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ T.n = 1)}
        => phiCut T M'.1)
      = Set.range (fun M : {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)}
        => phiCut S M.1) := by
    ext r
    constructor
    · rintro ⟨M', rfl⟩
      refine ⟨E.symm M', ?_⟩
      show phiCut S (E.symm M').1 = phiCut T M'.1
      rw [← key, Equiv.apply_symm_apply]
    · rintro ⟨M, rfl⟩
      exact ⟨E M, key M⟩
  unfold bigPhi
  first
  | exact congrArg sInf hr
  | (show sInf (Set.range _) = sInf (Set.range _)
     rw [hr])

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  unfold Result
  intro i j hij hpos
  have hΦ : bigPhi (w.sys j) = bigPhi (w.sys i) := bigPhi_iso _ _ hij
  have hj := hH j (by rw [hΦ]; exact hpos)
  have hi := hH i hpos
  refine ⟨hj.1, ?_, hi.2.2 j hij⟩
  rw [hj.2.1, hi.2.1, hΦ]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  unfold Result at h
  have hiso : CausalIso (wNo.sys 0) (wNo.sys 0) :=
    ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩
  exact (h 0 0 hiso selfLoop_phi_pos).1
