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
/-- Two binary elements wired crosswise: element `i` copies the other element. -/
def swMech (i : Fin 2) (x : St 2) : ℝ :=
  if x (Equiv.swap (0 : Fin 2) 1 i) then 1 else 0

/-- One tick of the oscillator: element 0 ON, element 1 OFF. -/
def sA : St 2 := ![true, false]

/-- The next tick: element 0 OFF, element 1 ON. -/
def sB : St 2 := ![false, true]

lemma swMech_nonneg (i : Fin 2) (x : St 2) : 0 ≤ swMech i x := by
  unfold swMech; split_ifs <;> norm_num

lemma swMech_le_one (i : Fin 2) (x : St 2) : swMech i x ≤ 1 := by
  unfold swMech; split_ifs <;> norm_num

lemma sum_St2 (f : St 2 → ℝ) :
    ∑ z : St 2, f z =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  have huniv : (Finset.univ : Finset (St 2)) =
      {![true, true], ![true, false], ![false, true], ![false, false]} := by
    first
    | (ext z
       simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
       have hz : z = ![z 0, z 1] := by
         funext k
         fin_cases k <;> first | rfl | simp
       rw [hz]
       cases h0 : z 0 <;> cases h1 : z 1 <;> simp)
    | decide
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  all_goals first
    | (ring; done)
    | decide
    | (simp; done)
    | (simp [funext_iff, Fin.forall_fin_two]; done)

lemma oscA_reach : 0 < ∑ a : St 2, tpmOf swMech a sA := by
  simp only [tpmOf, Fin.prod_univ_two, sum_St2]
  norm_num [swMech, sA]

lemma oscB_reach : 0 < ∑ a : St 2, tpmOf swMech a sB := by
  simp only [tpmOf, Fin.prod_univ_two, sum_St2]
  norm_num [swMech, sB]

/-- The crossed oscillator at the tick where element 0 holds the bit. -/
abbrev oscA : PhysSystem :=
  { n := 2
    mech := swMech
    mech_nonneg := swMech_nonneg
    mech_le_one := swMech_le_one
    state := sA
    reachable := oscA_reach }

/-- The same oscillator one tick later, where element 1 holds the bit. -/
abbrev oscB : PhysSystem :=
  { n := 2
    mech := swMech
    mech_nonneg := swMech_nonneg
    mech_le_one := swMech_le_one
    state := sB
    reachable := oscB_reach }

/-- At both ticks the oscillator has experience, at least one bit of it each time,
and the two experiences have the same quality. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, w.sys i = oscA → w.sys j = oscB →
    w.conscious i ∧ w.conscious j ∧
    Real.log 2 ≤ w.quantity i ∧ Real.log 2 ≤ w.quantity j ∧
    w.quality i = w.quality j

-- @@ Proof
/-- The dynamics: each tick turns into the other with probability 1. -/
theorem tick : tpmOf swMech sA sB = 1 ∧ tpmOf swMech sB sA = 1 := by
  constructor
  · simp only [tpmOf, Fin.prod_univ_two]
    norm_num [swMech, sA, sB]
  · simp only [tpmOf, Fin.prod_univ_two]
    norm_num [swMech, sA, sB]

/-- The two ticks are physically different states. -/
lemma sA_ne_sB : sA ≠ sB := by
  intro h
  have h0 := congrFun h 0
  simp [sA, sB] at h0

lemma ne0 : (({0} : Finset (Fin 2))ᶜ).Nonempty := ⟨1, by first | simp | decide⟩

lemma ne1 : (({1} : Finset (Fin 2))ᶜ).Nonempty := ⟨0, by first | simp | decide⟩

lemma cut0_src (x : St 2) : cutMech swMech {0} 0 x = swMech 0 x := by
  rw [cutMech, if_pos ne0,
    if_neg (show (0 : Fin 2) ∉ ({0} : Finset (Fin 2))ᶜ by first | simp | decide)]

lemma cut0_tgt (x : St 2) : cutMech swMech {0} 1 x = 1 / 2 := by
  rw [cutMech, if_pos ne0,
    if_pos (show (1 : Fin 2) ∈ ({0} : Finset (Fin 2))ᶜ by first | simp | decide), sum_St2]
  cases h : x 1 <;> norm_num [swMech, h, Fin.forall_fin_two]

lemma cut1_src (x : St 2) : cutMech swMech {1} 1 x = swMech 1 x := by
  rw [cutMech, if_pos ne1,
    if_neg (show (1 : Fin 2) ∉ ({1} : Finset (Fin 2))ᶜ by first | simp | decide)]

lemma cut1_tgt (x : St 2) : cutMech swMech {1} 0 x = 1 / 2 := by
  rw [cutMech, if_pos ne1,
    if_pos (show (0 : Fin 2) ∈ ({1} : Finset (Fin 2))ᶜ by first | simp | decide), sum_St2]
  cases h : x 0 <;> norm_num [swMech, h, Fin.forall_fin_two]

lemma fin2_cases : ∀ c : Fin 2, c = 0 ∨ c = 1 := by
  first
  | decide
  | (intro c; fin_cases c <;> simp)

lemma M_cases (M : Finset (Fin 2)) (h1 : M.Nonempty) (h2 : Mᶜ.Nonempty) :
    M = {0} ∨ M = {1} := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rw [Finset.mem_compl] at hb
  have hab : a ≠ b := fun h => hb (by rw [← h]; exact ha)
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · exact absurd rfl hab
  · left
    ext k
    rcases fin2_cases k with rfl | rfl <;> simp [ha, hb]
  · right
    ext k
    rcases fin2_cases k with rfl | rfl <;> simp [ha, hb]
  · exact absurd rfl hab

/-! Repertoire values for the tick `sA` (true past and future: `sB`). -/

lemma cA : causeRep swMech sA sB = 1 := by
  simp only [causeRep, tpmOf, Fin.prod_univ_two, sum_St2]
  norm_num [swMech, sA, sB]

lemma eA : effectRep swMech sA sB = 1 := by
  simp only [effectRep, tpmOf, Fin.prod_univ_two]
  norm_num [swMech, sA, sB]

lemma cA0 : causeRep (cutMech swMech {0}) sA sB = 1 / 2 := by
  simp only [causeRep, tpmOf, Fin.prod_univ_two, sum_St2, cut0_src, cut0_tgt]
  norm_num [swMech, sA, sB]

lemma eA0 : effectRep (cutMech swMech {0}) sA sB = 1 / 2 := by
  simp only [effectRep, tpmOf, Fin.prod_univ_two, cut0_src, cut0_tgt]
  norm_num [swMech, sA, sB]

lemma cA1 : causeRep (cutMech swMech {1}) sA sB = 1 / 2 := by
  simp only [causeRep, tpmOf, Fin.prod_univ_two, sum_St2, cut1_src, cut1_tgt]
  norm_num [swMech, sA, sB]

lemma eA1 : effectRep (cutMech swMech {1}) sA sB = 1 / 2 := by
  simp only [effectRep, tpmOf, Fin.prod_univ_two, cut1_src, cut1_tgt]
  norm_num [swMech, sA, sB]

/-! Repertoire values for the tick `sB` (true past and future: `sA`). -/

lemma cB : causeRep swMech sB sA = 1 := by
  simp only [causeRep, tpmOf, Fin.prod_univ_two, sum_St2]
  norm_num [swMech, sA, sB]

lemma eB : effectRep swMech sB sA = 1 := by
  simp only [effectRep, tpmOf, Fin.prod_univ_two]
  norm_num [swMech, sA, sB]

lemma cB0 : causeRep (cutMech swMech {0}) sB sA = 1 / 2 := by
  simp only [causeRep, tpmOf, Fin.prod_univ_two, sum_St2, cut0_src, cut0_tgt]
  norm_num [swMech, sA, sB]

lemma eB0 : effectRep (cutMech swMech {0}) sB sA = 1 / 2 := by
  simp only [effectRep, tpmOf, Fin.prod_univ_two, cut0_src, cut0_tgt]
  norm_num [swMech, sA, sB]

lemma cB1 : causeRep (cutMech swMech {1}) sB sA = 1 / 2 := by
  simp only [causeRep, tpmOf, Fin.prod_univ_two, sum_St2, cut1_src, cut1_tgt]
  norm_num [swMech, sA, sB]

lemma eB1 : effectRep (cutMech swMech {1}) sB sA = 1 / 2 := by
  simp only [effectRep, tpmOf, Fin.prod_univ_two, cut1_src, cut1_tgt]
  norm_num [swMech, sA, sB]

/-! From repertoires to Φ. -/

lemma log2_le_idiff {n : ℕ} (P Q : St n → ℝ) (x : St n)
    (hP : P x = 1) (hQ : Q x = 1 / 2) : Real.log 2 ≤ idiff P Q := by
  have h := idiff_ge P Q x
  rw [hP, hQ] at h
  have e : (1 : ℝ) * Real.log (1 / (1 / 2)) = Real.log 2 := by
    norm_num
  linarith

lemma phiCut_ge (S : PhysSystem) (M : Finset (Fin S.n)) (xc xe : St S.n)
    (h1 : causeRep S.mech S.state xc = 1)
    (h2 : causeRep (cutMech S.mech M) S.state xc = 1 / 2)
    (h3 : effectRep S.mech S.state xe = 1)
    (h4 : effectRep (cutMech S.mech M) S.state xe = 1 / 2) :
    Real.log 2 ≤ phiCut S M := by
  unfold phiCut
  exact le_min (log2_le_idiff _ _ xc h1 h2) (log2_le_idiff _ _ xe h3 h4)

lemma phiCut_A0 : Real.log 2 ≤ phiCut oscA ({0} : Finset (Fin 2)) :=
  phiCut_ge oscA ({0} : Finset (Fin 2)) sB sB cA cA0 eA eA0

lemma phiCut_A1 : Real.log 2 ≤ phiCut oscA ({1} : Finset (Fin 2)) :=
  phiCut_ge oscA ({1} : Finset (Fin 2)) sB sB cA cA1 eA eA1

lemma phiCut_B0 : Real.log 2 ≤ phiCut oscB ({0} : Finset (Fin 2)) :=
  phiCut_ge oscB ({0} : Finset (Fin 2)) sA sA cB cB0 eB eB0

lemma phiCut_B1 : Real.log 2 ≤ phiCut oscB ({1} : Finset (Fin 2)) :=
  phiCut_ge oscB ({1} : Finset (Fin 2)) sA sA cB cB1 eB eB1

lemma bigPhi_A : Real.log 2 ≤ bigPhi oscA := by
  unfold bigPhi
  have : Nonempty {M : Finset (Fin oscA.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ oscA.n = 1)} :=
    ⟨⟨({0} : Finset (Fin 2)), ⟨(0 : Fin 2), Finset.mem_singleton_self _⟩, Or.inl ne0⟩⟩
  refine le_ciInf (fun M => ?_)
  obtain ⟨M, hM1, hM2⟩ := M
  have hc : Mᶜ.Nonempty := hM2.resolve_right (by decide)
  rcases M_cases M hM1 hc with rfl | rfl
  · exact phiCut_A0
  · exact phiCut_A1

lemma bigPhi_B : Real.log 2 ≤ bigPhi oscB := by
  unfold bigPhi
  have : Nonempty {M : Finset (Fin oscB.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ oscB.n = 1)} :=
    ⟨⟨({0} : Finset (Fin 2)), ⟨(0 : Fin 2), Finset.mem_singleton_self _⟩, Or.inl ne0⟩⟩
  refine le_ciInf (fun M => ?_)
  obtain ⟨M, hM1, hM2⟩ := M
  have hc : Mᶜ.Nonempty := hM2.resolve_right (by decide)
  rcases M_cases M hM1 hc with rfl | rfl
  · exact phiCut_B0
  · exact phiCut_B1

lemma oscA_phi_pos : 0 < bigPhi oscA :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) bigPhi_A

lemma oscB_phi_pos : 0 < bigPhi oscB :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) bigPhi_B

/-- Swapping the two wires turns one tick into the other: same causal structure. -/
lemma iso_AB : CausalIso oscA oscB := by
  refine ⟨(Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2), fun i x => ?_, ?_⟩
  · show swMech (Equiv.swap (0 : Fin 2) 1 i) (x ∘ (Equiv.swap (0 : Fin 2) 1).symm)
        = swMech i x
    first
    | (simp [swMech]; done)
    | (simp [swMech, Function.comp_def, Equiv.swap_apply_self]; done)
  · show sB = sA ∘ (Equiv.swap (0 : Fin 2) 1).symm
    first
    | decide
    | (funext k
       fin_cases k <;> first | rfl | decide | simp [sA, sB])

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  unfold Result
  intro i j hi hj
  have hpA : 0 < bigPhi (w.sys i) := by rw [hi]; exact oscA_phi_pos
  have hpB : 0 < bigPhi (w.sys j) := by rw [hj]; exact oscB_phi_pos
  obtain ⟨hcA, hqA, hisoA⟩ := hw i hpA
  obtain ⟨hcB, hqB, _⟩ := hw j hpB
  have hiso : CausalIso (w.sys i) (w.sys j) := by rw [hi, hj]; exact iso_AB
  refine ⟨hcA, hcB, ?_, ?_, (hisoA j hiso).symm⟩
  · rw [hqA, hi]; exact bigPhi_A
  · rw [hqB, hj]; exact bigPhi_B

/-- Both ticks have experience of one bit each, but the two experiences differ in quality. -/
def wSplit : World where
  sys := fun k => if k = 0 then oscA else oscB
  conscious := fun _ => True
  quantity := fun _ => Real.log 2
  quality := fun k _ => (k : ℝ)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wSplit, fun h => ?_⟩
  have h0 : wSplit.sys 0 = oscA := by first | rfl | simp [wSplit]
  have h1 : wSplit.sys 1 = oscB := by first | rfl | simp [wSplit]
  have hq := (h 0 1 h0 h1).2.2.2.2
  have h2 := congrFun hq 0
  simp [wSplit] at h2
