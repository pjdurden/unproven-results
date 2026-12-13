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
/-- For any system with positive integrated information, every causally isomorphic
system (the same up to relabelling elements) is conscious, with the same quantity
and the same quality of experience. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i

-- @@ Proof
open Classical

/-- Relabelling global states along a relabelling of elements. -/
def rl_states {m n : ℕ} (e : Fin m ≃ Fin n) : St m ≃ St n where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := by
    funext i
    show x (e.symm (e i)) = x i
    rw [e.symm_apply_apply]
  right_inv y := by
    funext j
    show y (e (e.symm j)) = y j
    rw [e.apply_symm_apply]

lemma rl_range {ι ι' : Type} (f : ι → ℝ) (g : ι' → ℝ) (E : ι ≃ ι')
    (h : ∀ i, g (E i) = f i) : Set.range f = Set.range g := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨E i, h i⟩
  · rintro ⟨j, rfl⟩
    exact ⟨E.symm j, by rw [← h (E.symm j), E.apply_symm_apply]⟩

lemma rl_iInf {ι ι' : Type} (f : ι → ℝ) (g : ι' → ℝ) (E : ι ≃ ι')
    (h : ∀ i, g (E i) = f i) : iInf f = iInf g := by
  first
  | exact congrArg (sInf : Set ℝ → ℝ) (rl_range f g E h)
  | (unfold iInf; rw [rl_range f g E h])

lemma rl_iSup {ι ι' : Type} (f : ι → ℝ) (g : ι' → ℝ) (E : ι ≃ ι')
    (h : ∀ i, g (E i) = f i) : iSup f = iSup g := by
  first
  | exact congrArg (sSup : Set ℝ → ℝ) (rl_range f g E h)
  | (unfold iSup; rw [rl_range f g E h])

lemma rl_tpm {m n : ℕ} (e : Fin m ≃ Fin n) {p : Fin m → St m → ℝ}
    {q : Fin n → St n → ℝ} (hq : ∀ i x, q (e i) (x ∘ e.symm) = p i x)
    (x y : St m) :
    tpmOf q (x ∘ e.symm) (y ∘ e.symm) = tpmOf p x y := by
  unfold tpmOf
  symm
  first
  | exact Fintype.prod_equiv e _ _ (fun i => by
      simp only [Function.comp_apply, Equiv.symm_apply_apply, hq])
  | (rw [← e.prod_comp]
     exact Finset.prod_congr rfl (fun i _ => by
       simp only [Function.comp_apply, Equiv.symm_apply_apply, hq]))

lemma rl_sum {m n : ℕ} (e : Fin m ≃ Fin n) (F : St m → ℝ) (G : St n → ℝ)
    (h : ∀ x, G (x ∘ e.symm) = F x) : ∑ y, G y = ∑ x, F x := by
  symm
  first
  | exact Fintype.sum_equiv (rl_states e) F G (fun x => (h x).symm)
  | (rw [← (rl_states e).sum_comp G]
     exact Finset.sum_congr rfl (fun x _ => (h x).symm))

lemma rl_cause {m n : ℕ} (e : Fin m ≃ Fin n) {p : Fin m → St m → ℝ}
    {q : Fin n → St n → ℝ} (hq : ∀ i x, q (e i) (x ∘ e.symm) = p i x)
    (s x : St m) :
    causeRep q (s ∘ e.symm) (x ∘ e.symm) = causeRep p s x := by
  unfold causeRep
  rw [rl_tpm e hq x s]
  congr 1
  exact rl_sum e (fun a => tpmOf p a s) (fun b => tpmOf q b (s ∘ e.symm))
    (fun a => rl_tpm e hq a s)

lemma rl_effect {m n : ℕ} (e : Fin m ≃ Fin n) {p : Fin m → St m → ℝ}
    {q : Fin n → St n → ℝ} (hq : ∀ i x, q (e i) (x ∘ e.symm) = p i x)
    (s x : St m) :
    effectRep q (s ∘ e.symm) (x ∘ e.symm) = effectRep p s x := by
  unfold effectRep
  exact rl_tpm e hq s x

lemma rl_idiff {m n : ℕ} (e : Fin m ≃ Fin n) (P Q : St m → ℝ) (P' Q' : St n → ℝ)
    (hP : ∀ x, P' (x ∘ e.symm) = P x) (hQ : ∀ x, Q' (x ∘ e.symm) = Q x) :
    idiff P' Q' = idiff P Q := by
  unfold idiff
  symm
  exact rl_iSup (fun x => P x * Real.log (P x / Q x))
    (fun y => P' y * Real.log (P' y / Q' y)) (rl_states e)
    (fun x => by
      show P' (x ∘ e.symm) * Real.log (P' (x ∘ e.symm) / Q' (x ∘ e.symm)) =
        P x * Real.log (P x / Q x)
      rw [hP, hQ])

lemma rl_mem {m n : ℕ} (e : Fin m ≃ Fin n) (M : Finset (Fin m)) (j : Fin n) :
    j ∈ M.map e.toEmbedding ↔ e.symm j ∈ M := by
  first
  | exact Finset.mem_map_equiv
  | (refine ⟨fun h => ?_, fun h => Finset.mem_map.mpr ⟨e.symm j, h, by simp⟩⟩
     obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
     simpa using ha)

lemma rl_mem' {m n : ℕ} (e : Fin m ≃ Fin n) (M : Finset (Fin m)) (i : Fin m) :
    e i ∈ M.map e.toEmbedding ↔ i ∈ M := by
  rw [rl_mem, e.symm_apply_apply]

lemma rl_map_nonempty {m n : ℕ} (e : Fin m ≃ Fin n) (M : Finset (Fin m)) :
    (M.map e.toEmbedding).Nonempty ↔ M.Nonempty := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨e.symm j, (rl_mem e M j).mp hj⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, (rl_mem' e M i).mpr hi⟩

lemma rl_compl_nonempty {m n : ℕ} (e : Fin m ≃ Fin n) (M : Finset (Fin m)) :
    (M.map e.toEmbedding)ᶜ.Nonempty ↔ Mᶜ.Nonempty := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨e.symm j, ?_⟩
    rw [Finset.mem_compl] at hj ⊢
    rwa [rl_mem] at hj
  · rintro ⟨i, hi⟩
    refine ⟨e i, ?_⟩
    rw [Finset.mem_compl] at hi ⊢
    rwa [rl_mem']

lemma rl_tgt {m n : ℕ} (e : Fin m ≃ Fin n) (M : Finset (Fin m)) (i : Fin m) :
    e i ∈ (if (M.map e.toEmbedding)ᶜ.Nonempty then (M.map e.toEmbedding)ᶜ
      else M.map e.toEmbedding) ↔ i ∈ (if Mᶜ.Nonempty then Mᶜ else M) := by
  by_cases h : Mᶜ.Nonempty
  · rw [if_pos ((rl_compl_nonempty e M).mpr h), if_pos h, Finset.mem_compl,
      Finset.mem_compl, rl_mem']
  · rw [if_neg (fun h' => h ((rl_compl_nonempty e M).mp h')), if_neg h, rl_mem']

lemma rl_cut {m n : ℕ} (e : Fin m ≃ Fin n) {p : Fin m → St m → ℝ}
    {q : Fin n → St n → ℝ} (hq : ∀ i x, q (e i) (x ∘ e.symm) = p i x)
    (M : Finset (Fin m)) (i : Fin m) (x : St m) :
    cutMech q (M.map e.toEmbedding) (e i) (x ∘ e.symm) = cutMech p M i x := by
  unfold cutMech
  by_cases hi : i ∈ (if Mᶜ.Nonempty then Mᶜ else M)
  · rw [if_pos ((rl_tgt e M i).mpr hi), if_pos hi, Finset.card_map]
    congr 1
    apply rl_sum e
    intro z
    show (if (∀ k, k ∉ M.map e.toEmbedding → (z ∘ e.symm) k = (x ∘ e.symm) k)
        then q (e i) (z ∘ e.symm) else 0) =
      (if (∀ k, k ∉ M → z k = x k) then p i z else 0)
    rw [hq]
    by_cases hz : ∀ k, k ∉ M → z k = x k
    · have hz' : ∀ k, k ∉ M.map e.toEmbedding → (z ∘ e.symm) k = (x ∘ e.symm) k :=
        fun k hk => hz (e.symm k) (fun h => hk ((rl_mem e M k).mpr h))
      rw [if_pos hz, if_pos hz']
    · have hz' : ¬ ∀ k, k ∉ M.map e.toEmbedding →
          (z ∘ e.symm) k = (x ∘ e.symm) k := by
        intro h
        apply hz
        intro k hk
        have := h (e k) (fun h' => hk ((rl_mem' e M k).mp h'))
        simpa using this
      rw [if_neg hz, if_neg hz']
  · rw [if_neg (fun h => hi ((rl_tgt e M i).mp h)), if_neg hi, hq]

lemma rl_phiCut {S T : PhysSystem} (e : Fin S.n ≃ Fin T.n)
    (hm : ∀ i x, T.mech (e i) (x ∘ e.symm) = S.mech i x)
    (hs : T.state = S.state ∘ e.symm) (M : Finset (Fin S.n)) :
    phiCut T (M.map e.toEmbedding) = phiCut S M := by
  have hc : ∀ i x, cutMech T.mech (M.map e.toEmbedding) (e i) (x ∘ e.symm) =
      cutMech S.mech M i x := fun i x => rl_cut e hm M i x
  have h1 : idiff (causeRep T.mech T.state)
      (causeRep (cutMech T.mech (M.map e.toEmbedding)) T.state) =
      idiff (causeRep S.mech S.state) (causeRep (cutMech S.mech M) S.state) := by
    rw [hs]
    exact rl_idiff e _ _ _ _
      (fun x => rl_cause e (p := S.mech) (q := T.mech) hm S.state x)
      (fun x => rl_cause e (p := cutMech S.mech M)
        (q := cutMech T.mech (M.map e.toEmbedding)) hc S.state x)
  have h2 : idiff (effectRep T.mech T.state)
      (effectRep (cutMech T.mech (M.map e.toEmbedding)) T.state) =
      idiff (effectRep S.mech S.state) (effectRep (cutMech S.mech M) S.state) := by
    rw [hs]
    exact rl_idiff e _ _ _ _
      (fun x => rl_effect e (p := S.mech) (q := T.mech) hm S.state x)
      (fun x => rl_effect e (p := cutMech S.mech M)
        (q := cutMech T.mech (M.map e.toEmbedding)) hc S.state x)
  unfold phiCut
  rw [h1, h2]

/-- Relabelling of cuts. -/
def rl_finset {m n : ℕ} (e : Fin m ≃ Fin n) : Finset (Fin m) ≃ Finset (Fin n) where
  toFun M := M.map e.toEmbedding
  invFun N := N.map e.symm.toEmbedding
  left_inv M := by
    show (M.map e.toEmbedding).map e.symm.toEmbedding = M
    ext i
    rw [rl_mem e.symm, Equiv.symm_symm, rl_mem']
  right_inv N := by
    show (N.map e.symm.toEmbedding).map e.toEmbedding = N
    ext j
    rw [rl_mem e, rl_mem' e.symm]

/-- Integrated information is invariant under relabelling the elements. -/
theorem bigPhi_relabel {S T : PhysSystem} (h : CausalIso S T) :
    bigPhi T = bigPhi S := by
  obtain ⟨e, hm, hs⟩ := h
  have hn : S.n = T.n := by
    first
    | simpa using Fintype.card_congr e
    | exact Fin.equiv_iff_eq.mp ⟨e⟩
  have hn1 : S.n = 1 ↔ T.n = 1 := by rw [hn]
  have hcond : ∀ M : Finset (Fin S.n),
      (M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)) ↔
      ((rl_finset e M).Nonempty ∧ ((rl_finset e M)ᶜ.Nonempty ∨ T.n = 1)) := by
    intro M
    show _ ↔ ((M.map e.toEmbedding).Nonempty ∧
      ((M.map e.toEmbedding)ᶜ.Nonempty ∨ T.n = 1))
    rw [rl_map_nonempty, rl_compl_nonempty, hn1]
  unfold bigPhi
  symm
  refine rl_iInf _ _ (Equiv.subtypeEquiv (rl_finset e) hcond :
    {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} ≃
    {N : Finset (Fin T.n) // N.Nonempty ∧ (Nᶜ.Nonempty ∨ T.n = 1)}) ?_
  intro M
  exact rl_phiCut e hm hs M.1

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  unfold Result
  intro i j hij hpos
  have hΦ : bigPhi (w.sys j) = bigPhi (w.sys i) := bigPhi_relabel hij
  have hposj : 0 < bigPhi (w.sys j) := by
    rw [hΦ]
    exact hpos
  obtain ⟨_, hqi, hquali⟩ := hH i hpos
  obtain ⟨hcj, hqj, _⟩ := hH j hposj
  refine ⟨hcj, ?_, hquali j hij⟩
  rw [hqj, hqi, hΦ]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  unfold Result at h
  have hiso : CausalIso selfSys selfSys := ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩
  exact (h 0 0 hiso selfLoop_phi_pos).1
