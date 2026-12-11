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
/-- Experience is invariant under causal isomorphism: any relabelled copy of a system
with nonzero integrated information has experience, with the same quantity and the
same quality as the original. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, CausalIso (w.sys i) (w.sys j) → 0 < bigPhi (w.sys i) →
    w.conscious j ∧ w.quantity j = w.quantity i ∧ w.quality j = w.quality i

-- @@ Proof
/-- Relabelling global states along a relabelling of elements. -/
def stEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : St m ≃ St n where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := by funext k; simp [Function.comp_apply]
  right_inv y := by funext k; simp [Function.comp_apply]

lemma stEquiv_apply {m n : ℕ} (e : Fin m ≃ Fin n) (x : St m) (k : Fin n) :
    stEquiv e x k = x (e.symm k) := rfl

lemma mem_map_e {m n : ℕ} (e : Fin m ≃ Fin n) (M : Finset (Fin m)) (k : Fin m) :
    e k ∈ M.map e.toEmbedding ↔ k ∈ M := by
  first
  | exact Finset.mem_map' e.toEmbedding
  | simp

lemma compl_map_nonempty {m n : ℕ} (e : Fin m ≃ Fin n) (M : Finset (Fin m)) :
    ((M.map e.toEmbedding)ᶜ).Nonempty ↔ Mᶜ.Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨e.symm k, ?_⟩
    rw [Finset.mem_compl] at hk ⊢
    intro hk'
    apply hk
    rw [← e.apply_symm_apply k]
    exact (mem_map_e e M _).mpr hk'
  · rintro ⟨k, hk⟩
    refine ⟨e k, ?_⟩
    rw [Finset.mem_compl] at hk ⊢
    rw [mem_map_e]
    exact hk

lemma tpm_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (p : Fin m → St m → ℝ)
    (q : Fin n → St n → ℝ) (h : ∀ i x, q (e i) (stEquiv e x) = p i x) (x y : St m) :
    tpmOf q (stEquiv e x) (stEquiv e y) = tpmOf p x y := by
  unfold tpmOf
  refine (Fintype.prod_equiv e _ _ (fun i => ?_)).symm
  have hy : stEquiv e y (e i) = y i := by rw [stEquiv_apply, e.symm_apply_apply]
  rw [hy, h]

lemma cause_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (p : Fin m → St m → ℝ)
    (q : Fin n → St n → ℝ) (h : ∀ i x, q (e i) (stEquiv e x) = p i x) (s x0 : St m) :
    causeRep q (stEquiv e s) (stEquiv e x0) = causeRep p s x0 := by
  unfold causeRep
  have hs : ∑ a, tpmOf q a (stEquiv e s) = ∑ a, tpmOf p a s :=
    (Fintype.sum_equiv (stEquiv e) (fun a => tpmOf p a s)
      (fun b => tpmOf q b (stEquiv e s))
      (fun a => (tpm_relabel e p q h a s).symm)).symm
  rw [hs, tpm_relabel e p q h]

lemma effect_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (p : Fin m → St m → ℝ)
    (q : Fin n → St n → ℝ) (h : ∀ i x, q (e i) (stEquiv e x) = p i x) (s x2 : St m) :
    effectRep q (stEquiv e s) (stEquiv e x2) = effectRep p s x2 := by
  unfold effectRep
  exact tpm_relabel e p q h s x2

lemma idiff_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (P Q : St m → ℝ) (P' Q' : St n → ℝ)
    (hP : ∀ x, P' (stEquiv e x) = P x) (hQ : ∀ x, Q' (stEquiv e x) = Q x) :
    idiff P' Q' = idiff P Q := by
  apply le_antisymm
  · unfold idiff
    refine ciSup_le (fun y => ?_)
    obtain ⟨x, rfl⟩ := (stEquiv e).surjective y
    rw [hP, hQ]
    exact idiff_ge P Q x
  · unfold idiff
    refine ciSup_le (fun x => ?_)
    rw [← hP, ← hQ]
    exact idiff_ge P' Q' (stEquiv e x)

lemma cut_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (p : Fin m → St m → ℝ)
    (q : Fin n → St n → ℝ) (h : ∀ i x, q (e i) (stEquiv e x) = p i x)
    (M : Finset (Fin m)) (i : Fin m) (x : St m) :
    cutMech q (M.map e.toEmbedding) (e i) (stEquiv e x) = cutMech p M i x := by
  have hc := compl_map_nonempty e M
  have hT : (e i ∈ (if ((M.map e.toEmbedding)ᶜ).Nonempty then (M.map e.toEmbedding)ᶜ
      else M.map e.toEmbedding)) ↔ (i ∈ (if Mᶜ.Nonempty then Mᶜ else M)) := by
    by_cases hM : Mᶜ.Nonempty
    · have hM' : ((M.map e.toEmbedding)ᶜ).Nonempty := hc.mpr hM
      rw [if_pos hM', if_pos hM, Finset.mem_compl, Finset.mem_compl, mem_map_e]
    · have hM' : ¬ ((M.map e.toEmbedding)ᶜ).Nonempty := fun h' => hM (hc.mp h')
      rw [if_neg hM', if_neg hM, mem_map_e]
  unfold cutMech
  by_cases hi : i ∈ (if Mᶜ.Nonempty then Mᶜ else M)
  · have hi' := hT.mpr hi
    first
    | rw [if_pos hi, if_pos hi', Finset.card_map]
    | simp only [hi, hi', ↓reduceIte, Finset.card_map]
    congr 1
    refine (Fintype.sum_equiv (stEquiv e) _ _ (fun z => ?_)).symm
    have hcond : (∀ k, k ∉ M.map e.toEmbedding → stEquiv e z k = stEquiv e x k) ↔
        (∀ k, k ∉ M → z k = x k) := by
      constructor
      · intro H k hk
        have hk2 : e k ∉ M.map e.toEmbedding := by rw [mem_map_e]; exact hk
        have := H (e k) hk2
        simp only [stEquiv_apply, Equiv.symm_apply_apply] at this
        exact this
      · intro H k hk
        have hk' : e.symm k ∉ M := by
          intro h'
          apply hk
          rw [← e.apply_symm_apply k]
          exact (mem_map_e e M _).mpr h'
        simp only [stEquiv_apply]
        exact H (e.symm k) hk'
    by_cases hz : ∀ k, k ∉ M → z k = x k
    · rw [if_pos hz, if_pos (hcond.mpr hz), h]
    · rw [if_neg hz, if_neg (fun h' => hz (hcond.mp h'))]
  · have hi' := fun h' => hi (hT.mp h')
    first
    | rw [if_neg hi, if_neg hi', h]
    | (simp only [hi, hi', ↓reduceIte]; exact h i x)

lemma phiCut_relabel (S T : PhysSystem) (e : Fin S.n ≃ Fin T.n)
    (hm : ∀ i x, T.mech (e i) (stEquiv e x) = S.mech i x)
    (hs : T.state = stEquiv e S.state) (M : Finset (Fin S.n)) :
    phiCut T (M.map e.toEmbedding) = phiCut S M := by
  have hcut : ∀ i x, cutMech T.mech (M.map e.toEmbedding) (e i) (stEquiv e x) =
      cutMech S.mech M i x := cut_relabel e S.mech T.mech hm M
  unfold phiCut
  rw [hs]
  rw [idiff_relabel e (causeRep S.mech S.state) (causeRep (cutMech S.mech M) S.state)
      (causeRep T.mech (stEquiv e S.state))
      (causeRep (cutMech T.mech (M.map e.toEmbedding)) (stEquiv e S.state))
      (cause_relabel e S.mech T.mech hm S.state)
      (cause_relabel e (cutMech S.mech M) (cutMech T.mech (M.map e.toEmbedding))
        hcut S.state)]
  rw [idiff_relabel e (effectRep S.mech S.state) (effectRep (cutMech S.mech M) S.state)
      (effectRep T.mech (stEquiv e S.state))
      (effectRep (cutMech T.mech (M.map e.toEmbedding)) (stEquiv e S.state))
      (effect_relabel e S.mech T.mech hm S.state)
      (effect_relabel e (cutMech S.mech M) (cutMech T.mech (M.map e.toEmbedding))
        hcut S.state)]

lemma iInf_equiv {α β : Type*} (E : α ≃ β) (f : β → ℝ) :
    ⨅ a, f (E a) = ⨅ b, f b := by
  have hr : Set.range (fun a => f (E a)) = Set.range f := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨E a, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨E.symm b, by simp⟩
  show sInf (Set.range _) = sInf (Set.range _)
  exact congrArg sInf hr

/-- Integrated information is invariant under causal isomorphism. -/
theorem bigPhi_relabel (S T : PhysSystem) (hST : CausalIso S T) :
    bigPhi T = bigPhi S := by
  obtain ⟨e, hm, hs⟩ := hST
  have hm' : ∀ i x, T.mech (e i) (stEquiv e x) = S.mech i x := hm
  have hs' : T.state = stEquiv e S.state := hs
  have hn : S.n = T.n := by simpa using Fintype.card_congr e
  have hadm : ∀ M : Finset (Fin S.n),
      (M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)) ↔
      ((M.map e.toEmbedding).Nonempty ∧ ((M.map e.toEmbedding)ᶜ.Nonempty ∨ T.n = 1)) := by
    intro M
    refine and_congr Finset.map_nonempty.symm
      (or_congr (compl_map_nonempty e M).symm ?_)
    constructor <;> intro h <;> omega
  let E : {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} ≃
      {M : Finset (Fin T.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ T.n = 1)} :=
    Equiv.subtypeEquiv e.finsetCongr hadm
  unfold bigPhi
  rw [← iInf_equiv E]
  exact iInf_congr (fun M => phiCut_relabel S T e hm' hs' M.1)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  unfold Result
  intro i j hij hpos
  have hΦ : bigPhi (w.sys j) = bigPhi (w.sys i) := bigPhi_relabel _ _ hij
  have hposj : 0 < bigPhi (w.sys j) := by rw [hΦ]; exact hpos
  obtain ⟨_, hqi, hquali⟩ := hw i hpos
  obtain ⟨hcj, hqj, _⟩ := hw j hposj
  exact ⟨hcj, by rw [hqj, hqi, hΦ], hquali j hij⟩

lemma selfIso : CausalIso selfSys selfSys :=
  ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  unfold Result at h
  exact (h 0 0 selfIso selfLoop_phi_pos).1
