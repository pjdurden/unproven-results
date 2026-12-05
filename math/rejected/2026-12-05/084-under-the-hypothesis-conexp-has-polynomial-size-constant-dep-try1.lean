-- @@ Hyp
/-- Tape alphabet: blank is `none`, input bits are `some (Sum.inl b)`,
and there are `g` additional work symbols. -/
abbrev TapeSym (g : ℕ) : Type := Option (Bool ⊕ Fin g)

/-- Nondeterministic single-tape Turing machines. -/
structure NTM where
  states : ℕ
  extra : ℕ
  start : Fin states
  accepting : Set (Fin states)
  trans : Fin states → TapeSym extra →
    Set (Fin states × TapeSym extra × Turing.Dir)

/-- Configurations: a state and a tape. -/
abbrev NTM.Cfg (M : NTM) : Type := Fin M.states × Turing.Tape (TapeSym M.extra)

/-- The initial configuration on an input word. -/
def NTM.init (M : NTM) (x : List Bool) : M.Cfg :=
  (M.start,
    Turing.Tape.mk₁ (x.map (fun b => (some (Sum.inl b) : TapeSym M.extra))))

/-- One nondeterministic step: write, then move. -/
def NTM.Step (M : NTM) (c c' : M.Cfg) : Prop :=
  ∃ (q : Fin M.states) (a : TapeSym M.extra) (d : Turing.Dir),
    (q, a, d) ∈ M.trans c.1 c.2.head ∧
    c' = (q, Turing.Tape.move d (Turing.Tape.write a c.2))

/-- `M.Reach t c c'`: some computation path of exactly `t` steps goes from `c` to `c'`. -/
def NTM.Reach (M : NTM) : ℕ → M.Cfg → M.Cfg → Prop
  | 0, c, c' => c = c'
  | t + 1, c, c' => ∃ e : M.Cfg, M.Step c e ∧ NTM.Reach M t e c'

/-- Some computation path halts in an accepting state. -/
def NTM.Accepts (M : NTM) (x : List Bool) : Prop :=
  ∃ (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c ∧
    (∀ c' : M.Cfg, ¬ M.Step c c') ∧ c.1 ∈ M.accepting

/-- Nondeterministic exponential time: every path has length at most `2^(n^k+k)`. -/
def InNEXP (L : Set (List Bool)) : Prop :=
  ∃ (M : NTM) (k : ℕ), ∀ x : List Bool,
    (∀ (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c → t ≤ 2 ^ (x.length ^ k + k)) ∧
    (x ∈ L ↔ M.Accepts x)

/-- Gates with unbounded fan-in over a wire type `W`. -/
inductive Gate (W : Type) : Type
  | neg (w : W) : Gate W
  | conj (S : Finset W) : Gate W
  | disj (S : Finset W) : Gate W
  | thr (k : ℕ) (S : Finset W) : Gate W

/-- The wires feeding a gate. -/
def Gate.wires {W : Type} : Gate W → Finset W
  | .neg w => {w}
  | .conj S => S
  | .disj S => S
  | .thr _ S => S

/-- When a gate outputs true, given the values on the wires. -/
def Gate.holds {W : Type} (u : W → Bool) : Gate W → Prop
  | .neg w => u w = false
  | .conj S => ∀ w ∈ S, u w = true
  | .disj S => ∃ w ∈ S, u w = true
  | .thr k S => k ≤ (S.filter (fun w => u w = true)).card

/-- Threshold circuits on `n` inputs with `size` gates. Levels strictly increase
along wires between gates, so the circuit is acyclic. -/
structure ThrCircuit (n : ℕ) where
  size : ℕ
  gate : Fin size → Gate (Fin n ⊕ Fin size)
  out : Fin size
  level : Fin size → ℕ
  level_lt : ∀ i j : Fin size, Sum.inr j ∈ (gate i).wires → level j < level i

/-- The circuit accepts `x`: the (unique) consistent gate valuation is true at the output. -/
def ThrCircuit.Accepts {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) : Prop :=
  ∃ v : Fin C.size → Bool,
    (∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)) ∧ v C.out = true

/-- Non-uniform TC0: constant depth `d`, polynomial size `n^c + c`. -/
def InTC0 (L : Set (List Bool)) : Prop :=
  ∃ d c : ℕ, ∀ n : ℕ, ∃ C : ThrCircuit n,
    C.size ≤ n ^ c + c ∧ (∀ i, C.level i < d) ∧
    ∀ x : Fin n → Bool, C.Accepts x ↔ List.ofFn x ∈ L

/-- NEXP is contained in (non-uniform) TC0. -/
def Hypothesis : Prop :=
  ∀ L : Set (List Bool), InNEXP L → InTC0 L

-- @@ Stmt
/-- coNEXP is contained in non-uniform TC0. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP Lᶜ → InTC0 L

-- @@ Proof
def Gate.map {W W' : Type} (e : W ↪ W') : Gate W → Gate W'
  | .neg w => .neg (e w)
  | .conj S => .conj (S.map e)
  | .disj S => .disj (S.map e)
  | .thr k S => .thr k (S.map e)

lemma Gate.wires_map {W W' : Type} (e : W ↪ W') (g : Gate W) :
    (g.map e).wires = g.wires.map e := by
  cases g <;> simp [Gate.map, Gate.wires]

lemma Gate.holds_map {W W' : Type} (e : W ↪ W') (u : W' → Bool) (g : Gate W) :
    (g.map e).holds u ↔ g.holds (u ∘ e) := by
  cases g with
  | neg w => simp [Gate.map, Gate.holds, Function.comp_apply]
  | conj S => simp [Gate.map, Gate.holds, Function.comp_apply]
  | disj S => simp [Gate.map, Gate.holds, Function.comp_apply]
  | thr k S =>
    show k ≤ ((S.map e).filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => (u ∘ e) w = true)).card
    rw [Finset.filter_map, Finset.card_map]
    try rfl

lemma Gate.holds_congr {W : Type} (g : Gate W) (u u' : W → Bool)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    show u w = false ↔ u' w = false
    rw [h w (by simp [Gate.wires])]
  | conj S =>
    show (∀ a ∈ S, u a = true) ↔ ∀ a ∈ S, u' a = true
    constructor
    · intro H a ha
      rw [← h a ha]
      exact H a ha
    · intro H a ha
      rw [h a ha]
      exact H a ha
  | disj S =>
    show (∃ a ∈ S, u a = true) ↔ ∃ a ∈ S, u' a = true
    constructor
    · rintro ⟨a, ha, hu⟩
      exact ⟨a, ha, by rw [← h a ha]; exact hu⟩
    · rintro ⟨a, ha, hu⟩
      exact ⟨a, ha, by rw [h a ha]; exact hu⟩
  | thr k S =>
    have hS : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h w hw])
    show k ≤ (S.filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => u' w = true)).card
    rw [hS]

lemma bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

def ThrCircuit.Consistent {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) : Prop :=
  ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)

lemma ThrCircuit.consistent_unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    {v w : Fin C.size → Bool} (hv : C.Consistent x v) (hw : C.Consistent x w) :
    v = w := by
  have key : ∀ k, ∀ i, C.level i < k → v i = w i := by
    intro k
    induction k with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      have hc : (C.gate i).holds (Sum.elim x v) ↔ (C.gate i).holds (Sum.elim x w) := by
        apply Gate.holds_congr
        intro u hu
        cases u with
        | inl a => rfl
        | inr j =>
          simp only [Sum.elim_inr]
          have hj := C.level_lt i j hu
          exact ih j (by omega)
      apply bool_eq_of_iff
      rw [hv i, hw i]
      exact hc
  funext i
  exact key _ i (Nat.lt_succ_self _)

section
open Classical

def ThrCircuit.iter {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ℕ → Fin C.size → Bool
  | 0 => fun _ => false
  | m + 1 => fun i => decide ((C.gate i).holds (Sum.elim x (ThrCircuit.iter C x m)))

lemma ThrCircuit.iter_stable {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∀ k, ∀ i, C.level i < k → ∀ m, k ≤ m → C.iter x m i = C.iter x k i := by
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [ThrCircuit.iter]
    apply bool_eq_of_iff
    simp only [decide_eq_true_eq]
    apply Gate.holds_congr
    intro u hu
    cases u with
    | inl a => rfl
    | inr j =>
      simp only [Sum.elim_inr]
      have hj := C.level_lt i j hu
      exact ih j (by omega) m' (by omega)

lemma ThrCircuit.exists_consistent {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∃ v, C.Consistent x v := by
  obtain ⟨D, hD⟩ : ∃ D, ∀ i, C.level i < D :=
    ⟨(Finset.univ.sup C.level) + 1,
      fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  refine ⟨C.iter x D, fun i => ?_⟩
  have h := C.iter_stable x D i (hD i) (D + 1) (by omega)
  rw [← h]
  simp only [ThrCircuit.iter, decide_eq_true_eq]

end

def liftEmb (n s : ℕ) : (Fin n ⊕ Fin s) ↪ (Fin n ⊕ Fin (s + 1)) where
  toFun := Sum.map id Fin.succ
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all

@[simp] lemma liftEmb_inl (n s : ℕ) (a : Fin n) :
    liftEmb n s (Sum.inl a) = Sum.inl a := rfl

@[simp] lemma liftEmb_inr (n s : ℕ) (j : Fin s) :
    liftEmb n s (Sum.inr j) = Sum.inr j.succ := rfl

def negGate {n : ℕ} (C : ThrCircuit n) : Fin (C.size + 1) → Gate (Fin n ⊕ Fin (C.size + 1)) :=
  Fin.cons (α := fun _ => Gate (Fin n ⊕ Fin (C.size + 1))) (Gate.neg (Sum.inr C.out.succ))
    (fun i => (C.gate i).map (liftEmb n C.size))

def negLevel {n : ℕ} (C : ThrCircuit n) (d : ℕ) : Fin (C.size + 1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) d C.level

lemma negGate_zero {n : ℕ} (C : ThrCircuit n) :
    negGate C 0 = Gate.neg (Sum.inr C.out.succ) := by
  simp [negGate]

lemma negGate_succ {n : ℕ} (C : ThrCircuit n) (i : Fin C.size) :
    negGate C i.succ = (C.gate i).map (liftEmb n C.size) := by
  simp [negGate]

lemma negLevel_zero {n : ℕ} (C : ThrCircuit n) (d : ℕ) : negLevel C d 0 = d := by
  simp [negLevel]

lemma negLevel_succ {n : ℕ} (C : ThrCircuit n) (d : ℕ) (i : Fin C.size) :
    negLevel C d i.succ = C.level i := by
  simp [negLevel]

def negCircuit {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d) :
    ThrCircuit n where
  size := C.size + 1
  gate := negGate C
  out := 0
  level := negLevel C d
  level_lt := by
    intro i j hj
    induction i using Fin.cases with
    | zero =>
      rw [negGate_zero] at hj
      simp only [Gate.wires, Finset.mem_singleton, Sum.inr.injEq] at hj
      subst hj
      rw [negLevel_zero, negLevel_succ]
      exact hd _
    | succ i =>
      rw [negGate_succ, Gate.wires_map, Finset.mem_map] at hj
      obtain ⟨w, hw, hwj⟩ := hj
      cases w with
      | inl a => simp at hwj
      | inr j' =>
        rw [liftEmb_inr, Sum.inr.injEq] at hwj
        subst hwj
        rw [negLevel_succ, negLevel_succ]
        exact C.level_lt i j' hw

lemma negCircuit_accepts {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d)
    (x : Fin n → Bool) : (negCircuit C d hd).Accepts x ↔ ¬ C.Accepts x := by
  show (∃ v : Fin (C.size + 1) → Bool,
      (∀ i, v i = true ↔ (negGate C i).holds (Sum.elim x v)) ∧ v 0 = true) ↔ ¬ C.Accepts x
  have hcomp : ∀ v' : Fin (C.size + 1) → Bool,
      (Sum.elim x v') ∘ (liftEmb n C.size) = Sum.elim x (fun i => v' i.succ) := by
    intro v'
    funext w
    cases w <;> rfl
  have hsucc : ∀ v' : Fin (C.size + 1) → Bool, ∀ i : Fin C.size,
      (negGate C i.succ).holds (Sum.elim x v') ↔
        (C.gate i).holds (Sum.elim x (fun j => v' j.succ)) := by
    intro v' i
    rw [negGate_succ, Gate.holds_map, hcomp]
  have hzero : ∀ v' : Fin (C.size + 1) → Bool,
      (negGate C 0).holds (Sum.elim x v') ↔ v' C.out.succ = false := by
    intro v'
    rw [negGate_zero]
    rfl
  constructor
  · rintro ⟨v', hv', hout⟩ ⟨w, hw, hwout⟩
    have hcons : C.Consistent x (fun i => v' i.succ) := by
      intro i
      show v' i.succ = true ↔ _
      rw [hv' i.succ, hsucc]
    have heq := C.consistent_unique x hcons hw
    have h0 := (hv' 0).1 hout
    rw [hzero] at h0
    have h1 : v' C.out.succ = w C.out := congrFun heq C.out
    rw [h0, hwout] at h1
    exact absurd h1 (by decide)
  · intro hna
    obtain ⟨v, hv⟩ := C.exists_consistent x
    have hvout : v C.out = false := by
      cases h : v C.out
      · rfl
      · exact absurd (show C.Accepts x from ⟨v, hv, h⟩) hna
    refine ⟨Fin.cons (α := fun _ => Bool) true v, fun i => ?_, by simp⟩
    induction i using Fin.cases with
    | zero =>
      rw [hzero]
      simp [hvout]
    | succ i =>
      rw [hsucc]
      simp only [Fin.cons_succ]
      exact hv i

lemma tc0_compl {L : Set (List Bool)} (h : InTC0 L) : InTC0 Lᶜ := by
  obtain ⟨d, c, hC⟩ := h
  refine ⟨d + 1, c + 2, fun n => ?_⟩
  obtain ⟨C, hsize, hlev, hacc⟩ := hC n
  refine ⟨negCircuit C d hlev, ?_, ?_, ?_⟩
  · show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    have h1 : n ^ c ≤ n ^ (c + 2) + 1 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        cases c <;> simp
      · have := Nat.pow_le_pow_right h (show c ≤ c + 2 by omega)
        omega
    omega
  · show ∀ i : Fin (C.size + 1), negLevel C d i < d + 1
    intro i
    induction i using Fin.cases with
    | zero =>
      have := negLevel_zero C d
      omega
    | succ i =>
      have h1 := negLevel_succ C d i
      have h2 := hlev i
      omega
  · intro x
    rw [negCircuit_accepts, hacc x, Set.mem_compl_iff]

theorem main : Hypothesis → Result := by
  intro hyp L hL
  have h := tc0_compl (hyp _ hL)
  rwa [compl_compl] at h

theorem reverse : Result → Hypothesis := by
  intro hres L hL
  have h := tc0_compl (hres Lᶜ (by rwa [compl_compl]))
  rwa [compl_compl] at h
