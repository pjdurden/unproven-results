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
/-- Causal duplicates (relabelled copies) of a system with positive integrated
information have experience, and exactly the same amount of it. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i

-- @@ Proof
/-- Relabelling of global states along a relabelling of elements. -/
def relab {n m : ℕ} (e : Fin n ≃ Fin m) : St n ≃ St m where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := by
    funext k
    simp
  right_inv y := by
    funext k
    simp

lemma relab_apply {n m : ℕ} (e : Fin n ≃ Fin m) (x : St n) :
    relab e x = x ∘ e.symm := rfl

lemma wsup_equiv {α β : Type} (E : α ≃ β) (g : β → ℝ) :
    (⨆ a, g (E a)) = ⨆ b, g b := by
  unfold iSup
  congr 1
  ext t
  simp only [Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨E a, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨E.symm b, by simp⟩

lemma winf_equiv {α β : Type} (E : α ≃ β) (g : β → ℝ) :
    (⨅ a, g (E a)) = ⨅ b, g b := by
  unfold iInf
  congr 1
  ext t
  simp only [Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨E a, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨E.symm b, by simp⟩

lemma tpm_relab {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin n → St n → ℝ)
    (q : Fin m → St m → ℝ) (hq : ∀ i x, q (e i) (x ∘ e.symm) = p i x) (x y : St n) :
    tpmOf q (relab e x) (relab e y) = tpmOf p x y := by
  unfold tpmOf
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [relab_apply, relab_apply, hq]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

lemma cause_relab {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin n → St n → ℝ)
    (q : Fin m → St m → ℝ) (hq : ∀ i x, q (e i) (x ∘ e.symm) = p i x) (s : St n) :
    ∀ x, causeRep q (relab e s) (relab e x) = causeRep p s x := by
  intro x
  have hsum : ∑ a : St m, tpmOf q a (relab e s) = ∑ a : St n, tpmOf p a s := by
    rw [← Equiv.sum_comp (relab e)]
    simp only [tpm_relab e p q hq]
  unfold causeRep
  rw [hsum, tpm_relab e p q hq]

lemma effect_relab {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin n → St n → ℝ)
    (q : Fin m → St m → ℝ) (hq : ∀ i x, q (e i) (x ∘ e.symm) = p i x) (s : St n) :
    ∀ x, effectRep q (relab e s) (relab e x) = effectRep p s x := by
  intro x
  unfold effectRep
  exact tpm_relab e p q hq s x

lemma map_compl_nonempty {n m : ℕ} (e : Fin n ≃ Fin m) (M : Finset (Fin n)) :
    ((M.map e.toEmbedding)ᶜ).Nonempty ↔ Mᶜ.Nonempty := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨e.symm j, ?_⟩
    rw [Finset.mem_compl] at hj ⊢
    intro h
    apply hj
    rw [Finset.mem_map_equiv]
    exact h
  · rintro ⟨k, hk⟩
    refine ⟨e k, ?_⟩
    rw [Finset.mem_compl] at hk ⊢
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact hk

lemma cut_relab {n m : ℕ} (e : Fin n ≃ Fin m) (p : Fin n → St n → ℝ)
    (q : Fin m → St m → ℝ) (hq : ∀ i x, q (e i) (x ∘ e.symm) = p i x)
    (M : Finset (Fin n)) :
    ∀ i x, cutMech q (M.map e.toEmbedding) (e i) (x ∘ e.symm) = cutMech p M i x := by
  intro i x
  have hmem : ∀ k : Fin n, e k ∈ M.map e.toEmbedding ↔ k ∈ M := by
    intro k
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have htgt : e i ∈ (if ((M.map e.toEmbedding)ᶜ).Nonempty then (M.map e.toEmbedding)ᶜ
      else M.map e.toEmbedding) ↔ i ∈ (if Mᶜ.Nonempty then Mᶜ else M) := by
    by_cases hc : Mᶜ.Nonempty
    · rw [if_pos ((map_compl_nonempty e M).2 hc), if_pos hc, Finset.mem_compl,
        Finset.mem_compl, hmem]
    · rw [if_neg (mt (map_compl_nonempty e M).1 hc), if_neg hc, hmem]
  have hcond : ∀ w : St n,
      (∀ k, k ∉ M.map e.toEmbedding → relab e w k = (x ∘ e.symm) k) ↔
      (∀ k, k ∉ M → w k = x k) := by
    intro w
    simp only [relab_apply, Function.comp_apply]
    constructor
    · intro h k hk
      have h' := h (e k) (by rw [hmem]; exact hk)
      rwa [Equiv.symm_apply_apply] at h'
    · intro h j hj
      apply h
      intro hm
      apply hj
      have h' := (hmem (e.symm j)).2 hm
      rwa [Equiv.apply_symm_apply] at h'
  unfold cutMech
  by_cases hi : i ∈ (if Mᶜ.Nonempty then Mᶜ else M)
  · rw [if_pos hi, if_pos (htgt.2 hi), Finset.card_map]
    congr 1
    rw [← Equiv.sum_comp (relab e)]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hw : ∀ k, k ∉ M → w k = x k
    · rw [if_pos ((hcond w).2 hw), if_pos hw, relab_apply, hq]
    · rw [if_neg (mt (hcond w).1 hw), if_neg hw]
  · rw [if_neg hi, if_neg (mt htgt.1 hi), hq]

lemma idiff_relab {n m : ℕ} (e : Fin n ≃ Fin m) (P Q : St n → ℝ) (P' Q' : St m → ℝ)
    (hP : ∀ x, P' (relab e x) = P x) (hQ : ∀ x, Q' (relab e x) = Q x) :
    idiff P' Q' = idiff P Q := by
  unfold idiff
  rw [← wsup_equiv (relab e) (fun y => P' y * Real.log (P' y / Q' y))]
  simp only [hP, hQ]

lemma phiCut_relab (S T : PhysSystem) (e : Fin S.n ≃ Fin T.n)
    (hm : ∀ i x, T.mech (e i) (x ∘ e.symm) = S.mech i x)
    (hs : T.state = S.state ∘ e.symm) (M : Finset (Fin S.n)) :
    phiCut T (M.map e.toEmbedding) = phiCut S M := by
  have hs' : T.state = relab e S.state := by
    rw [relab_apply]
    exact hs
  have hcm := cut_relab e S.mech T.mech hm M
  unfold phiCut
  rw [hs']
  rw [idiff_relab e (causeRep S.mech S.state) (causeRep (cutMech S.mech M) S.state)
        (causeRep T.mech (relab e S.state))
        (causeRep (cutMech T.mech (M.map e.toEmbedding)) (relab e S.state))
        (cause_relab e S.mech T.mech hm S.state)
        (cause_relab e (cutMech S.mech M) (cutMech T.mech (M.map e.toEmbedding)) hcm
          S.state),
      idiff_relab e (effectRep S.mech S.state) (effectRep (cutMech S.mech M) S.state)
        (effectRep T.mech (relab e S.state))
        (effectRep (cutMech T.mech (M.map e.toEmbedding)) (relab e S.state))
        (effect_relab e S.mech T.mech hm S.state)
        (effect_relab e (cutMech S.mech M) (cutMech T.mech (M.map e.toEmbedding)) hcm
          S.state)]

/-- Integrated information is invariant under relabelling of elements. -/
lemma bigPhi_relab (S T : PhysSystem) (h : CausalIso S T) : bigPhi T = bigPhi S := by
  unfold CausalIso at h
  obtain ⟨e, hm, hs⟩ := h
  have hn : S.n = T.n := by simpa using Fintype.card_congr e
  have hcond : ∀ M : Finset (Fin S.n), (M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)) ↔
      ((M.map e.toEmbedding).Nonempty ∧ ((M.map e.toEmbedding)ᶜ.Nonempty ∨ T.n = 1)) := by
    intro M
    rw [Finset.map_nonempty, map_compl_nonempty e M]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.imp id (fun h => by omega)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2.imp id (fun h => by omega)⟩
  let E : {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} ≃
      {M : Finset (Fin T.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ T.n = 1)} :=
    e.finsetCongr.subtypeEquiv (fun M => hcond M)
  have hfun : (fun a => phiCut T (E a).1) = fun M => phiCut S M.1 := by
    funext M
    exact phiCut_relab S T e hm hs M.1
  unfold bigPhi
  rw [← winf_equiv E (fun M => phiCut T M.1)]
  exact congrArg iInf hfun

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  unfold Result
  intro i j hiso hpos
  have hΦ : bigPhi (w.sys j) = bigPhi (w.sys i) := bigPhi_relab _ _ hiso
  have hposj : 0 < bigPhi (w.sys j) := by
    rw [hΦ]
    exact hpos
  obtain ⟨_, hqi, _⟩ := hH i hpos
  obtain ⟨hcj, hqj, _⟩ := hH j hposj
  exact ⟨hcj, by rw [hqj, hqi, hΦ]⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  unfold Result at h
  have hiso : CausalIso (wNo.sys 0) (wNo.sys 0) := by
    unfold CausalIso
    exact ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩
  exact (h 0 0 hiso selfLoop_phi_pos).1
