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
/-- Every element keeps at least `δ` of noise: whatever the present state, it turns ON
with probability between `δ` and `1 - δ`. -/
def NoiseFloor (δ : ℝ) (S : PhysSystem) : Prop :=
  ∀ (i : Fin S.n) (x : St S.n), δ ≤ S.mech i x ∧ S.mech i x ≤ 1 - δ

/-- With noise floor `δ`, integrated systems have experience whose quantity is positive
but exponentially small in the number of elements. Hence, for each threshold `q`, there
is a size beyond which no such system has experience of quantity `q` or more. -/
def Result (w : World) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    (∀ i : ℕ, NoiseFloor δ (w.sys i) → 0 < bigPhi (w.sys i) →
      w.conscious i ∧ 0 < w.quantity i ∧
      w.quantity i ≤ (1 - δ) ^ (w.sys i).n * Real.log ((1 - δ) / δ)) ∧
    (∀ q : ℝ, 0 < q → ∃ N : ℕ, ∀ i : ℕ,
      NoiseFloor δ (w.sys i) → 0 < bigPhi (w.sys i) →
      q ≤ w.quantity i → (w.sys i).n ≤ N)

-- @@ Proof
open Classical

/-! ### Cutting preserves the noise floor -/

lemma ite_bd {c : Prop} {inst : Decidable c} {a b l u : ℝ}
    (ha : l ≤ a ∧ a ≤ u) (hb : l ≤ b ∧ b ≤ u) :
    l ≤ (if c then a else b) ∧ (if c then a else b) ≤ u := by
  split_ifs <;> assumption

lemma flip_bd {b : Bool} {m δ : ℝ} (h : δ ≤ m ∧ m ≤ 1 - δ) :
    δ ≤ (if b then m else 1 - m) ∧ (if b then m else 1 - m) ≤ 1 - δ :=
  ite_bd h ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Exactly `2 ^ |M|` states agree with `x` outside `M`. -/
lemma count_agree {n : ℕ} (M : Finset (Fin n)) (x : St n) (c : St n → Prop)
    {inst : DecidablePred c} (hc : ∀ z, c z ↔ ∀ k, k ∉ M → z k = x k) :
    ∑ z : St n, (if c z then (1 : ℝ) else 0) = (2 : ℝ) ^ M.card := by
  have h : Finset.univ.filter c
      = Fintype.piFinset
          (fun k : Fin n => if k ∈ M then (Finset.univ : Finset Bool) else {x k}) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hc]
    constructor
    · intro hz k
      by_cases hk : k ∈ M
      · simp [hk]
      · simp [hk, hz k hk]
    · intro hz k hk
      have h1 := hz k
      rw [if_neg hk] at h1
      exact Finset.mem_singleton.mp h1
  have h2 : ∀ k : Fin n,
      (if k ∈ M then (Finset.univ : Finset Bool) else {x k}).card
        = if k ∈ M then (2 : ℕ) else 1 := by
    intro k
    by_cases hk : k ∈ M <;> simp [hk]
  have h3 : ∏ k ∈ M, (if k ∈ M then (2 : ℕ) else 1)
      = ∏ k : Fin n, (if k ∈ M then (2 : ℕ) else 1) :=
    Finset.prod_subset (Finset.subset_univ M) (fun k _ hk => if_neg hk)
  have h4 : ∏ k ∈ M, (if k ∈ M then (2 : ℕ) else 1) = ∏ k ∈ M, (2 : ℕ) :=
    Finset.prod_congr rfl (fun k hk => if_pos hk)
  have hcard : (Fintype.piFinset
      (fun k : Fin n => if k ∈ M then (Finset.univ : Finset Bool) else {x k})).card
      = 2 ^ M.card := by
    refine (Fintype.card_piFinset _).trans
      ((Finset.prod_congr rfl (fun k _ => h2 k)).trans ?_)
    rw [← h3, h4, Finset.prod_const]
  rw [Finset.sum_boole, h]
  exact_mod_cast hcard

/-- An average of numbers in `[l, u]` lies in `[l, u]`. -/
lemma avg_bd {α : Type} [Fintype α] (c : α → Prop) {inst : DecidablePred c}
    (f : α → ℝ) {N l u : ℝ} (hN : 0 < N)
    (hc : ∑ z, (if c z then (1 : ℝ) else 0) = N)
    (hf : ∀ z, l ≤ f z ∧ f z ≤ u) :
    l ≤ (∑ z, if c z then f z else 0) / N ∧
      (∑ z, if c z then f z else 0) / N ≤ u := by
  constructor
  · rw [le_div_iff₀ hN, ← hc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    split_ifs <;> linarith [(hf z).1]
  · rw [div_le_iff₀ hN, ← hc, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    split_ifs <;> linarith [(hf z).2]

lemma cutMech_bd {n : ℕ} {δ : ℝ} (p : Fin n → St n → ℝ)
    (hp : ∀ i x, δ ≤ p i x ∧ p i x ≤ 1 - δ) (M : Finset (Fin n)) (i : Fin n)
    (x : St n) : δ ≤ cutMech p M i x ∧ cutMech p M i x ≤ 1 - δ := by
  unfold cutMech
  refine ite_bd ?_ (hp i x)
  refine avg_bd (fun z : St n => ∀ k, k ∉ M → z k = x k) (fun z => p i z)
    (N := (2 : ℝ) ^ M.card) (by positivity) ?_ (fun z => hp i z)
  exact count_agree M x (fun z : St n => ∀ k, k ∉ M → z k = x k) (fun z => Iff.rfl)

/-! ### A cut that disturbs only one element -/

lemma cutMech_off {n : ℕ} (p : Fin n → St n → ℝ) (M : Finset (Fin n)) (j : Fin n)
    (x : St n) (h : (Mᶜ).Nonempty) (hj : j ∈ M) : cutMech p M j x = p j x := by
  unfold cutMech
  refine if_neg ?_
  intro h'
  rw [if_pos h] at h'
  exact (Finset.mem_compl.mp h') hj

lemma exists_cut {n : ℕ} (i : Fin n) :
    ∃ M : Finset (Fin n), (M.Nonempty ∧ (Mᶜ.Nonempty ∨ n = 1)) ∧
      ∀ (p : Fin n → St n → ℝ) (x : St n) (j : Fin n), j ≠ i →
        cutMech p M j x = p j x := by
  have hi : i.val < n := i.isLt
  by_cases hn : n = 1
  · refine ⟨Finset.univ, ⟨⟨i, Finset.mem_univ i⟩, Or.inr hn⟩, ?_⟩
    intro p x j hj
    have hj' : j.val < n := j.isLt
    have hv : j.val = i.val := by omega
    exact (hj (Fin.ext hv)).elim
  · have hne : (({i}ᶜ : Finset (Fin n))ᶜ).Nonempty := ⟨i, by simp⟩
    refine ⟨{i}ᶜ, ⟨?_, Or.inl hne⟩, ?_⟩
    · by_cases h0 : i.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [Finset.mem_compl, Finset.mem_singleton]
        intro h
        have h' : 1 = i.val := congrArg Fin.val h
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [Finset.mem_compl, Finset.mem_singleton]
        intro h
        have h' : 0 = i.val := congrArg Fin.val h
        omega
    · intro p x j hj
      have hmem : j ∈ ({i}ᶜ : Finset (Fin n)) := by
        rw [Finset.mem_compl, Finset.mem_singleton]
        exact hj
      exact cutMech_off p ({i}ᶜ) j x hne hmem

/-! ### The loss under that cut -/

/-- A product of `n` nonnegative factors, each at most `c`, is at most `c ^ n`. -/
lemma prod_le_pow_size (c : ℝ) (n : ℕ) :
    ∀ a : Fin n → ℝ, (∀ j, 0 ≤ a j) → (∀ j, a j ≤ c) → ∏ j, a j ≤ c ^ n := by
  induction n with
  | zero =>
    intro a _ _
    simp
  | succ m ih =>
    intro a h0 h1
    have hrec : ∏ j : Fin m, a j.succ ≤ c ^ m :=
      ih (fun j => a j.succ) (fun j => h0 j.succ) (fun j => h1 j.succ)
    have hnn : 0 ≤ ∏ j : Fin m, a j.succ :=
      Finset.prod_nonneg (fun j _ => h0 j.succ)
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (h1 0) hrec hnn ((h0 0).trans (h1 0))

lemma prod_loss {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ j, δ ≤ a j ∧ a j ≤ 1 - δ) (hb : ∀ j, δ ≤ b j ∧ b j ≤ 1 - δ)
    (hab : ∀ j, j ≠ i → b j = a j) :
    (∏ j, a j) * Real.log ((∏ j, a j) / (∏ j, b j))
      ≤ (1 - δ) ^ n * Real.log ((1 - δ) / δ) := by
  have hap : ∀ j, 0 < a j := fun j => lt_of_lt_of_le hδ (ha j).1
  have hbp : ∀ j, 0 < b j := fun j => lt_of_lt_of_le hδ (hb j).1
  have hR : 0 < ∏ j ∈ Finset.univ.erase i, a j := Finset.prod_pos (fun j _ => hap j)
  have eA : ∏ j, a j = a i * ∏ j ∈ Finset.univ.erase i, a j :=
    (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)).symm
  have eR : ∏ j ∈ Finset.univ.erase i, b j = ∏ j ∈ Finset.univ.erase i, a j :=
    Finset.prod_congr rfl (fun j hj => hab j (Finset.ne_of_mem_erase hj))
  have eB : ∏ j, b j = b i * ∏ j ∈ Finset.univ.erase i, a j := by
    rw [← eR]
    exact (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)).symm
  have ratio : (∏ j, a j) / (∏ j, b j) = a i / b i := by
    rw [eA, eB]
    exact mul_div_mul_right _ _ hR.ne'
  have hle : ∏ j, a j ≤ (1 - δ) ^ n :=
    prod_le_pow_size (1 - δ) n a (fun j => (hap j).le) (fun j => (ha j).2)
  have hδ1 : 0 < 1 - δ := lt_of_lt_of_le (hap i) (ha i).2
  have hdiv : a i / b i ≤ (1 - δ) / δ := by
    rw [div_le_div_iff₀ (hbp i) hδ]
    exact mul_le_mul (ha i).2 (hb i).1 hδ.le hδ1.le
  have hlog : Real.log (a i / b i) ≤ Real.log ((1 - δ) / δ) :=
    Real.log_le_log (div_pos (hap i) (hbp i)) hdiv
  have hL : 0 ≤ Real.log ((1 - δ) / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    linarith [(ha i).1, (ha i).2]
  have hP : 0 ≤ ∏ j, a j := Finset.prod_nonneg (fun j _ => (hap j).le)
  rw [ratio]
  exact (mul_le_mul_of_nonneg_left hlog hP).trans (mul_le_mul_of_nonneg_right hle hL)

/-- Integrated information under a noise floor is exponentially small in the size. -/
lemma bigPhi_le (S : PhysSystem) {δ : ℝ} (hδ : 0 < δ) (hS : NoiseFloor δ S)
    (hpos : 0 < bigPhi S) :
    bigPhi S ≤ (1 - δ) ^ S.n * Real.log ((1 - δ) / δ) := by
  rcases isEmpty_or_nonempty {M : Finset (Fin S.n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} with hE | hE
  · exfalso
    have h : bigPhi S = 0 := by
      unfold bigPhi
      exact Real.iInf_of_isEmpty _
    linarith
  · obtain ⟨⟨M0, ⟨i, hi⟩, h0⟩⟩ := hE
    obtain ⟨M, hM, hoff⟩ := exists_cut i
    have h1 : bigPhi S ≤ phiCut S M := by
      have h := ciInf_le
        (f := fun M : {M : Finset (Fin S.n) //
          M.Nonempty ∧ (Mᶜ.Nonempty ∨ S.n = 1)} => phiCut S M.1)
        (Set.finite_range _).bddBelow ⟨M, hM⟩
      exact h
    have h2 : phiCut S M ≤ idiff (effectRep S.mech S.state)
        (effectRep (cutMech S.mech M) S.state) := min_le_right _ _
    have h3 : idiff (effectRep S.mech S.state)
        (effectRep (cutMech S.mech M) S.state)
        ≤ (1 - δ) ^ S.n * Real.log ((1 - δ) / δ) := by
      unfold idiff
      have : Nonempty (St S.n) := ⟨S.state⟩
      refine ciSup_le (fun y => ?_)
      exact prod_loss
        (fun j => if y j then S.mech j S.state else 1 - S.mech j S.state)
        (fun j => if y j then cutMech S.mech M j S.state
          else 1 - cutMech S.mech M j S.state)
        i hδ
        (fun j => flip_bd (hS j S.state))
        (fun j => flip_bd (cutMech_bd S.mech hS M j S.state))
        (fun j hj => by simp only [hoff S.mech S.state j hj])
    exact h1.trans (h2.trans h3)

/-! ### Main theorem -/

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Hypothesis at h
  unfold Result
  intro δ hδ hδ2
  have key : ∀ i : ℕ, NoiseFloor δ (w.sys i) → 0 < bigPhi (w.sys i) →
      w.conscious i ∧ 0 < w.quantity i ∧
      w.quantity i ≤ (1 - δ) ^ (w.sys i).n * Real.log ((1 - δ) / δ) := by
    intro i hf hp
    obtain ⟨hc, hq, _⟩ := h i hp
    refine ⟨hc, ?_, ?_⟩
    · rw [hq]; exact hp
    · rw [hq]; exact bigPhi_le (w.sys i) hδ hf hp
  refine ⟨key, ?_⟩
  intro q hq
  have hL : 0 ≤ Real.log ((1 - δ) / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    linarith
  have hL1 : 0 < Real.log ((1 - δ) / δ) + 1 := by linarith
  have hlt : 1 - δ < 1 := by linarith
  have h0 : 0 ≤ 1 - δ := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hq hL1) hlt
  refine ⟨N, fun i hf hp hqi => ?_⟩
  by_contra hcon
  have hle : N ≤ (w.sys i).n := (not_le.mp hcon).le
  have h1 := (key i hf hp).2.2
  have h2 : (1 - δ) ^ (w.sys i).n ≤ (1 - δ) ^ N :=
    pow_le_pow_of_le_one h0 hlt.le hle
  have h3 := mul_le_mul_of_nonneg_right h2 hL
  have h4 : 0 ≤ (1 - δ) ^ N := pow_nonneg h0 N
  rw [lt_div_iff₀ hL1, mul_add, mul_one] at hN
  linarith

/-! ### The hypothesis is needed: a noisy one-bit memory with Φ > 0 -/

def nzMech (_i : Fin 1) (x : St 1) : ℝ := if x 0 then 3 / 4 else 1 / 4

lemma nzMech_nonneg (i : Fin 1) (x : St 1) : 0 ≤ nzMech i x := by
  unfold nzMech; split_ifs <;> norm_num

lemma nzMech_le_one (i : Fin 1) (x : St 1) : nzMech i x ≤ 1 := by
  unfold nzMech; split_ifs <;> norm_num

lemma sum_nzMech : ∑ z : St 1, nzMech 0 z = 1 := by
  rw [sum_St1]; norm_num [nzMech]

lemma nz_reach : 0 < ∑ a : St 1, tpmOf nzMech a slState := by
  simp only [tpm_sl, sum_nzMech]
  norm_num

lemma cut_nz (x : St 1) : cutMech nzMech Finset.univ 0 x = 1 / 2 := by
  have h1 : ¬ ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty := by simp
  first
  | (simp [cutMech, h1, sum_nzMech]; done)
  | (norm_num [cutMech, h1, sum_nzMech]; done)
  | (have h2 : (0 : Fin 1) ∈ (if ((Finset.univ : Finset (Fin 1))ᶜ).Nonempty
        then (Finset.univ : Finset (Fin 1))ᶜ else Finset.univ) := by
       rw [if_neg h1]; exact Finset.mem_univ _
     have h3 : ∀ z : St 1,
         (if (∀ k, k ∉ (Finset.univ : Finset (Fin 1)) → z k = x k)
           then nzMech 0 z else 0) = nzMech 0 z :=
       fun z => if_pos (fun k hk => absurd (Finset.mem_univ k) hk)
     rw [cutMech, if_pos h2, Finset.sum_congr rfl (fun z _ => h3 z), sum_nzMech]
     norm_num)

lemma nzE1 : effectRep nzMech slState slState = 3 / 4 := by
  unfold effectRep
  rw [tpm_sl]
  simp [nzMech, slState]

lemma nzE2 : effectRep (cutMech nzMech Finset.univ) slState slState = 1 / 2 := by
  unfold effectRep
  rw [tpm_sl, cut_nz]

lemma nzC1 : causeRep nzMech slState slState = 3 / 4 := by
  unfold causeRep
  simp only [tpm_sl, sum_nzMech]
  simp [nzMech, slState]

lemma nzC2 : causeRep (cutMech nzMech Finset.univ) slState slState = 1 / 2 := by
  unfold causeRep
  simp only [tpm_sl, cut_nz, sum_St1]
  norm_num

/-- One element that keeps its state with probability 3/4, currently ON. -/
abbrev noisySys : PhysSystem :=
  { n := 1
    mech := nzMech
    mech_nonneg := nzMech_nonneg
    mech_le_one := nzMech_le_one
    state := slState
    reachable := nz_reach }

lemma phiCut_noisy : 3 / 4 * Real.log (3 / 2) ≤ phiCut noisySys Finset.univ := by
  have key : ∀ P Q : St 1 → ℝ, P slState = 3 / 4 → Q slState = 1 / 2 →
      3 / 4 * Real.log (3 / 2) ≤ idiff P Q := by
    intro P Q hP hQ
    have h := idiff_ge P Q slState
    rw [hP, hQ] at h
    have e : (3 : ℝ) / 4 / (1 / 2) = 3 / 2 := by norm_num
    rw [e] at h
    exact h
  unfold phiCut
  exact le_min (key _ _ nzC1 nzC2) (key _ _ nzE1 nzE2)

lemma bigPhi_noisy : 3 / 4 * Real.log (3 / 2) ≤ bigPhi noisySys := by
  unfold bigPhi
  have : Nonempty {M : Finset (Fin noisySys.n) //
      M.Nonempty ∧ (Mᶜ.Nonempty ∨ noisySys.n = 1)} :=
    ⟨⟨Finset.univ, ⟨(0 : Fin 1), Finset.mem_univ _⟩, Or.inr rfl⟩⟩
  refine le_ciInf (fun M => ?_)
  obtain ⟨M, ⟨j, hj⟩, _⟩ := M
  have hM : M = Finset.univ := by
    ext k
    simp only [Finset.mem_univ, iff_true]
    rw [Subsingleton.elim (α := Fin 1) k j]
    exact hj
  subst hM
  exact phiCut_noisy

lemma noisy_phi_pos : 0 < bigPhi noisySys :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num))) bigPhi_noisy

lemma noisy_floor : NoiseFloor (1 / 4) noisySys := by
  intro i x
  show (1 : ℝ) / 4 ≤ nzMech i x ∧ nzMech i x ≤ 1 - 1 / 4
  unfold nzMech
  split_ifs <;> constructor <;> norm_num

/-- Every system is the noisy one-bit memory, declared to have 100 units of experience. -/
def wHot : World where
  sys := fun _ => noisySys
  conscious := fun _ => True
  quantity := fun _ => 100
  quality := fun _ _ => 0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wHot, fun hR => ?_⟩
  unfold Result at hR
  have h : (100 : ℝ) ≤ (1 - 1 / 4) ^ 1 * Real.log ((1 - 1 / 4) / (1 / 4)) :=
    ((hR (1 / 4) (by norm_num) (by norm_num)).1 0 noisy_floor noisy_phi_pos).2.2
  have h3 : Real.log (((1 : ℝ) - 1 / 4) / (1 / 4)) ≤ 2 := by
    have e : ((1 : ℝ) - 1 / 4) / (1 / 4) = 3 := by norm_num
    rw [e]
    have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h4 : ((1 : ℝ) - 1 / 4) ^ 1 * Real.log ((1 - 1 / 4) / (1 / 4))
      ≤ (1 - 1 / 4) ^ 1 * 2 :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have h6 : (100 : ℝ) ≤ (1 - 1 / 4) ^ 1 * 2 := h.trans h4
  norm_num at h6
