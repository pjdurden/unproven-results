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
/-- The single-element system's mechanism depends on the state at all
(for `n = 1` this means it depends on its own present state). -/
def DependsOnSelf (S : PhysSystem) : Prop :=
  ∃ (k : Fin S.n) (x y : St S.n), S.mech k x ≠ S.mech k y

/-- Every one-bit system whose next state depends, however weakly and noisily,
on its present state has experience of strictly positive quantity. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, (w.sys i).n = 1 → DependsOnSelf (w.sys i) →
    w.conscious i ∧ 0 < w.quantity i

-- @@ Proof
open Classical

lemma pos_term (u v : ℝ) (hv : 0 < v) (h : v < u) : 0 < u * Real.log (u / v) :=
  mul_pos (lt_trans hv h) (Real.log_pos ((one_lt_div hv).mpr h))

lemma idiff_pos_of {n : ℕ} (P Q : St n → ℝ) (x : St n) (hv : 0 < Q x)
    (h : Q x < P x) : 0 < idiff P Q :=
  lt_of_lt_of_le (pos_term _ _ hv h) (idiff_ge P Q x)

lemma half_lt (u t : ℝ) (ht : 0 < t) (h : t < 2 * u) : 1 / 2 < u / t := by
  rw [lt_div_iff₀ ht]; linarith

lemma st1_cases (x : St 1) : x = (fun _ => true) ∨ x = (fun _ => false) := by
  cases h : x 0
  · right
    exact funext fun k => by rw [Subsingleton.elim k 0]; exact h
  · left
    exact funext fun k => by rw [Subsingleton.elim k 0]; exact h

lemma tpm1 (q : Fin 1 → St 1 → ℝ) (x y : St 1) :
    tpmOf q x y = if y 0 then q 0 x else 1 - q 0 x := by
  unfold tpmOf; rw [Fin.prod_univ_one]

lemma tpmT (q : Fin 1 → St 1 → ℝ) (x : St 1) :
    tpmOf q x (fun _ => true) = q 0 x := by
  rw [tpm1]; simp

lemma tpmF (q : Fin 1 → St 1 → ℝ) (x : St 1) :
    tpmOf q x (fun _ => false) = 1 - q 0 x := by
  rw [tpm1]; simp

lemma causeRep1 (q : Fin 1 → St 1 → ℝ) (s x0 : St 1) :
    causeRep q s x0 =
      tpmOf q x0 s / (tpmOf q (fun _ => true) s + tpmOf q (fun _ => false) s) := by
  unfold causeRep; rw [sum_St1]

lemma cut1 (p : Fin 1 → St 1 → ℝ) (x : St 1) :
    cutMech p Finset.univ 0 x = (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2 := by
  have h1 : ¬ ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty := by simp
  have h3 : ∀ z : St 1,
      (if (∀ k, k ∉ (Finset.univ : Finset (Fin 1)) → z k = x k)
        then p 0 z else 0) = p 0 z :=
    fun z => if_pos (fun k hk => absurd (Finset.mem_univ k) hk)
  have hc : (2 : ℝ) ^ (Finset.univ : Finset (Fin 1)).card = 2 := by simp
  rw [cutMech, if_neg h1, if_pos (Finset.mem_univ (0 : Fin 1)),
    Finset.sum_congr rfl (fun z _ => h3 z), sum_St1, hc]

lemma causeRep_const (q : Fin 1 → St 1 → ℝ) (s : St 1) (m : ℝ)
    (hq : ∀ x, q 0 x = m) (hm : 0 < m) (hm1 : m < 1) (x0 : St 1) :
    causeRep q s x0 = 1 / 2 := by
  unfold causeRep
  simp only [sum_St1, tpm1, hq]
  split_ifs
  · have h2 : m + m ≠ 0 := by intro h; linarith
    rw [div_eq_iff h2]; ring
  · have h2 : 1 - m + (1 - m) ≠ 0 := by intro h; linarith
    rw [div_eq_iff h2]; ring

lemma eff_pos (P Q : St 1 → ℝ) (c d m : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hne : c ≠ d)
    (hm : c + d = 2 * m)
    (hPT : P (fun _ => true) = c) (hPF : P (fun _ => false) = 1 - c)
    (hQT : Q (fun _ => true) = m) (hQF : Q (fun _ => false) = 1 - m) :
    0 < idiff P Q := by
  rcases lt_or_gt_of_ne hne with h | h
  · apply idiff_pos_of P Q (fun _ => false)
    · rw [hQF]; linarith
    · rw [hQF, hPF]; linarith
  · apply idiff_pos_of P Q (fun _ => true)
    · rw [hQT]; linarith
    · rw [hQT, hPT]; linarith

lemma cause_pos (P Q : St 1 → ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hne : α ≠ β)
    (hPT : P (fun _ => true) = α / (α + β)) (hPF : P (fun _ => false) = β / (α + β))
    (hQT : Q (fun _ => true) = 1 / 2) (hQF : Q (fun _ => false) = 1 / 2) :
    0 < idiff P Q := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hs : 0 < α + β := by linarith
    have key : 1 / 2 < β / (α + β) := half_lt β (α + β) hs (by linarith)
    apply idiff_pos_of P Q (fun _ => false)
    · rw [hQF]; norm_num
    · rw [hQF, hPF]; exact key
  · have hs : 0 < α + β := by linarith
    have key : 1 / 2 < α / (α + β) := half_lt α (α + β) hs (by linarith)
    apply idiff_pos_of P Q (fun _ => true)
    · rw [hQT]; norm_num
    · rw [hQT, hPT]; exact key

lemma cause_side (p : Fin 1 → St 1 → ℝ) (h0 : ∀ i x, 0 ≤ p i x)
    (h1 : ∀ i x, p i x ≤ 1) (s : St 1)
    (hab : p 0 (fun _ => true) ≠ p 0 (fun _ => false)) :
    0 < idiff (causeRep p s) (causeRep (cutMech p Finset.univ) s) := by
  have ha0 := h0 0 (fun _ => true)
  have hb0 := h0 0 (fun _ => false)
  have ha1 := h1 0 (fun _ => true)
  have hb1 := h1 0 (fun _ => false)
  have hm0 : 0 < (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2 := by
    rcases lt_or_gt_of_ne hab with h | h <;> linarith
  have hm1 : (p 0 (fun _ => true) + p 0 (fun _ => false)) / 2 < 1 := by
    rcases lt_or_gt_of_ne hab with h | h <;> linarith
  have hQ : ∀ x0, causeRep (cutMech p Finset.univ) s x0 = 1 / 2 :=
    causeRep_const (cutMech p Finset.univ) s _ (cut1 p) hm0 hm1
  rcases st1_cases s with rfl | rfl
  · exact cause_pos _ _ (p 0 (fun _ => true)) (p 0 (fun _ => false)) ha0 hb0 hab
      (by simp only [causeRep1, tpmT]) (by simp only [causeRep1, tpmT])
      (hQ _) (hQ _)
  · exact cause_pos _ _ (1 - p 0 (fun _ => true)) (1 - p 0 (fun _ => false))
      (by linarith) (by linarith) (fun h => hab (by linarith))
      (by simp only [causeRep1, tpmF]) (by simp only [causeRep1, tpmF])
      (hQ _) (hQ _)

lemma effect_side (p : Fin 1 → St 1 → ℝ) (h0 : ∀ i x, 0 ≤ p i x)
    (h1 : ∀ i x, p i x ≤ 1) (s : St 1)
    (hab : p 0 (fun _ => true) ≠ p 0 (fun _ => false)) :
    0 < idiff (effectRep p s) (effectRep (cutMech p Finset.univ) s) := by
  have ha0 := h0 0 (fun _ => true)
  have hb0 := h0 0 (fun _ => false)
  have ha1 := h1 0 (fun _ => true)
  have hb1 := h1 0 (fun _ => false)
  rcases st1_cases s with rfl | rfl
  · exact eff_pos _ _ (p 0 (fun _ => true)) (p 0 (fun _ => false))
      ((p 0 (fun _ => true) + p 0 (fun _ => false)) / 2)
      hb0 hb1 hab (by ring)
      (by simp only [effectRep, tpmT]) (by simp only [effectRep, tpmF])
      (by simp only [effectRep, tpmT, cut1]) (by simp only [effectRep, tpmF, cut1])
  · exact eff_pos _ _ (p 0 (fun _ => false)) (p 0 (fun _ => true))
      ((p 0 (fun _ => true) + p 0 (fun _ => false)) / 2)
      ha0 ha1 (fun h => hab h.symm) (by ring)
      (by simp only [effectRep, tpmT]) (by simp only [effectRep, tpmF])
      (by simp only [effectRep, tpmT, cut1]) (by simp only [effectRep, tpmF, cut1])

lemma le_bigPhi (S : PhysSystem) (c : ℝ) (M0 : Finset (Fin S.n)) (h0 : M0.Nonempty)
    (h1 : M0ᶜ.Nonempty ∨ S.n = 1)
    (H : ∀ M : Finset (Fin S.n), M.Nonempty → (Mᶜ.Nonempty ∨ S.n = 1) →
      c ≤ phiCut S M) :
    c ≤ bigPhi S := by
  unfold bigPhi
  have : Nonempty {M : Finset (Fin S.n) // M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} :=
    ⟨⟨M0, h0, h1⟩⟩
  exact le_ciInf (fun M => H M.1 M.2.1 M.2.2)

lemma phi_pos_lit (p : Fin 1 → St 1 → ℝ) (h0 : ∀ i x, 0 ≤ p i x)
    (h1 : ∀ i x, p i x ≤ 1) (s : St 1) (hr : 0 < ∑ a : St 1, tpmOf p a s)
    (hab : p 0 (fun _ => true) ≠ p 0 (fun _ => false)) :
    0 < bigPhi ⟨1, p, h0, h1, s, hr⟩ := by
  have hc : 0 < phiCut ⟨1, p, h0, h1, s, hr⟩ Finset.univ := by
    show 0 < min (idiff (causeRep p s) (causeRep (cutMech p Finset.univ) s))
      (idiff (effectRep p s) (effectRep (cutMech p Finset.univ) s))
    exact lt_min (cause_side p h0 h1 s hab) (effect_side p h0 h1 s hab)
  refine lt_of_lt_of_le hc
    (le_bigPhi (⟨1, p, h0, h1, s, hr⟩ : PhysSystem) _ Finset.univ
      ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩ (Or.inr rfl) ?_)
  intro M hM _
  obtain ⟨j, hj⟩ := hM
  have hMu : M = Finset.univ := by
    ext k
    simp only [Finset.mem_univ, iff_true]
    rw [Subsingleton.elim (α := Fin 1) k j]
    exact hj
  subst hMu
  exact le_rfl

/-- Physics: every one-element system whose mechanism depends on its own state has
positive integrated information. -/
lemma phi_pos_one (S : PhysSystem) (hn : S.n = 1) (hdep : DependsOnSelf S) :
    0 < bigPhi S := by
  rcases S with ⟨n, p, h0, h1, s, hr⟩
  change n = 1 at hn
  change ∃ (k : Fin n) (x y : St n), p k x ≠ p k y at hdep
  subst hn
  apply phi_pos_lit p h0 h1 s hr
  obtain ⟨k, x, y, hxy⟩ := hdep
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  intro hab
  apply hxy
  rcases st1_cases x with rfl | rfl <;> rcases st1_cases y with rfl | rfl
  · rfl
  · exact hab
  · exact hab.symm
  · rfl

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  unfold Result
  intro i hn hdep
  have hpos := phi_pos_one (w.sys i) hn hdep
  obtain ⟨hc, hq, _⟩ := hH i hpos
  refine ⟨hc, ?_⟩
  rw [hq]
  exact hpos

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wNo, fun h => ?_⟩
  unfold Result at h
  have hd : ∃ (k : Fin 1) (x y : St 1), slMech k x ≠ slMech k y :=
    ⟨0, fun _ => true, fun _ => false, by simp [slMech]⟩
  exact (h 0 rfl hd).1
