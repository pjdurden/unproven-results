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
def Result : Prop :=
  ∀ L : Set (List Bool), InNEXP Lᶜ → InTC0 L

-- @@ Proof
def Gate.map {W V : Type} (e : W ↪ V) : Gate W → Gate V
  | .neg w => .neg (e w)
  | .conj S => .conj (S.map e)
  | .disj S => .disj (S.map e)
  | .thr k S => .thr k (S.map e)

theorem Gate.wires_map {W V : Type} (e : W ↪ V) (g : Gate W) :
    (g.map e).wires = g.wires.map e := by
  cases g <;> simp [Gate.map, Gate.wires]

theorem Gate.holds_map {W V : Type} (e : W ↪ V) (u : V → Bool) (g : Gate W) :
    (g.map e).holds u ↔ g.holds (u ∘ ⇑e) := by
  cases g with
  | neg w => simp [Gate.map, Gate.holds]
  | conj S => simp [Gate.map, Gate.holds]
  | disj S => simp [Gate.map, Gate.holds]
  | thr k S =>
    show k ≤ ((S.map e).filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => (u ∘ ⇑e) w = true)).card
    rw [Finset.filter_map, Finset.card_map]
    rfl

theorem Gate.holds_congr {W : Type} {u u' : W → Bool} (g : Gate W)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    have hw : u w = u' w := h w (by simp [Gate.wires])
    simp only [Gate.holds, hw]
  | conj S =>
    simp only [Gate.holds]
    simp only [Gate.wires] at h
    constructor
    · intro hh w hw; rw [← h w hw]; exact hh w hw
    · intro hh w hw; rw [h w hw]; exact hh w hw
  | disj S =>
    simp only [Gate.holds]
    simp only [Gate.wires] at h
    constructor
    · rintro ⟨w, hw, hh⟩; exact ⟨w, hw, by rw [← h w hw]; exact hh⟩
    · rintro ⟨w, hw, hh⟩; exact ⟨w, hw, by rw [h w hw]; exact hh⟩
  | thr k S =>
    simp only [Gate.holds]
    simp only [Gate.wires] at h
    have hf : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h w hw])
    rw [hf]

theorem ThrCircuit.val_unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v w : Fin C.size → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v))
    (hw : ∀ i, w i = true ↔ (C.gate i).holds (Sum.elim x w)) : v = w := by
  have key : ∀ m, ∀ i, C.level i = m → v i = w i := by
    intro m
    induction' m using Nat.strong_induction_on with m ih
    intro i hi
    have hc : (C.gate i).holds (Sum.elim x v) ↔ (C.gate i).holds (Sum.elim x w) := by
      apply Gate.holds_congr
      intro u hu
      cases u with
      | inl a => rfl
      | inr j =>
        simp only [Sum.elim_inr]
        exact ih (C.level j) (by rw [← hi]; exact C.level_lt i j hu) j rfl
    by_cases h1 : v i = true
    · have h2 : w i = true := (hw i).2 (hc.1 ((hv i).1 h1))
      rw [h1, h2]
    · have h2 : w i ≠ true := fun h2 => h1 ((hv i).2 (hc.2 ((hw i).1 h2)))
      simp only [Bool.not_eq_true] at h1 h2
      rw [h1, h2]
  funext i
  exact key _ i rfl

theorem ThrCircuit.val_exists {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∃ v : Fin C.size → Bool, ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  classical
  let F : ∀ i : Fin C.size, (∀ j : Fin C.size, C.level j < C.level i → Bool) → Bool :=
    fun i rec => decide ((C.gate i).holds
      (Sum.elim x (fun j => if h : C.level j < C.level i then rec j h else false)))
  have wf : WellFounded (fun a b : Fin C.size => C.level a < C.level b) :=
    InvImage.wf C.level wellFounded_lt
  let v : Fin C.size → Bool := wf.fix F
  refine ⟨v, fun i => ?_⟩
  have hfix : v i = F i (fun j _ => v j) := wf.fix_eq F i
  rw [hfix]
  simp only [F, decide_eq_true_eq]
  apply Gate.holds_congr
  intro u hu
  cases u with
  | inl a => rfl
  | inr j => simp [C.level_lt i j hu]

theorem ThrCircuit.accepts_iff {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)) :
    C.Accepts x ↔ v C.out = true := by
  constructor
  · rintro ⟨w, hw, ho⟩
    rw [C.val_unique x v w hv hw]
    exact ho
  · intro h
    exact ⟨v, hv, h⟩

def negEmb (n s : ℕ) : (Fin n ⊕ Fin s) ↪ (Fin n ⊕ Fin (s + 1)) :=
  ⟨Sum.map id Fin.castSucc, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

theorem negEmb_apply (n s : ℕ) (u : Fin n ⊕ Fin s) :
    negEmb n s u = Sum.map id Fin.castSucc u := rfl

def ThrCircuit.negGate {n : ℕ} (C : ThrCircuit n) :
    Fin (C.size + 1) → Gate (Fin n ⊕ Fin (C.size + 1)) :=
  Fin.snoc (α := fun _ => Gate (Fin n ⊕ Fin (C.size + 1)))
    (fun i => (C.gate i).map (negEmb n C.size)) (Gate.neg (Sum.inr C.out.castSucc))

def ThrCircuit.negLevel {n : ℕ} (C : ThrCircuit n) : Fin (C.size + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) C.level (C.level C.out + 1)

theorem ThrCircuit.negGate_castSucc {n : ℕ} (C : ThrCircuit n) (i : Fin C.size) :
    C.negGate i.castSucc = (C.gate i).map (negEmb n C.size) := by
  simp [ThrCircuit.negGate]

theorem ThrCircuit.negGate_last {n : ℕ} (C : ThrCircuit n) :
    C.negGate (Fin.last C.size) = Gate.neg (Sum.inr C.out.castSucc) := by
  simp [ThrCircuit.negGate]

theorem ThrCircuit.negLevel_castSucc {n : ℕ} (C : ThrCircuit n) (i : Fin C.size) :
    C.negLevel i.castSucc = C.level i := by
  simp [ThrCircuit.negLevel]

theorem ThrCircuit.negLevel_last {n : ℕ} (C : ThrCircuit n) :
    C.negLevel (Fin.last C.size) = C.level C.out + 1 := by
  simp [ThrCircuit.negLevel]

theorem ThrCircuit.negLevel_lt {n : ℕ} (C : ThrCircuit n) (i j : Fin (C.size + 1))
    (hj : Sum.inr j ∈ (C.negGate i).wires) : C.negLevel j < C.negLevel i := by
  induction i using Fin.lastCases with
  | last =>
    rw [C.negGate_last] at hj
    simp only [Gate.wires, Finset.mem_singleton, Sum.inr.injEq] at hj
    subst hj
    rw [C.negLevel_last, C.negLevel_castSucc]
    omega
  | cast i =>
    rw [C.negGate_castSucc, Gate.wires_map, Finset.mem_map] at hj
    obtain ⟨w, hw, hwe⟩ := hj
    cases w with
    | inl a =>
      rw [negEmb_apply] at hwe
      simp at hwe
    | inr j' =>
      rw [negEmb_apply] at hwe
      simp only [Sum.map_inr, Sum.inr.injEq] at hwe
      subst hwe
      rw [C.negLevel_castSucc, C.negLevel_castSucc]
      exact C.level_lt i j' hw

def ThrCircuit.negate {n : ℕ} (C : ThrCircuit n) : ThrCircuit n where
  size := C.size + 1
  gate := C.negGate
  out := Fin.last C.size
  level := C.negLevel
  level_lt := C.negLevel_lt

theorem ThrCircuit.negate_accepts {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    C.negate.Accepts x ↔ ¬ C.Accepts x := by
  obtain ⟨v, hv⟩ := C.val_exists x
  obtain ⟨v', hv'def⟩ : ∃ v' : Fin (C.size + 1) → Bool,
      v' = Fin.snoc (α := fun _ => Bool) v (!(v C.out)) := ⟨_, rfl⟩
  have hvc : ∀ i : Fin C.size, v' i.castSucc = v i := by
    intro i; simp [hv'def]
  have hvl : v' (Fin.last C.size) = !(v C.out) := by simp [hv'def]
  have hcomp : (Sum.elim x v') ∘ ⇑(negEmb n C.size) = Sum.elim x v := by
    funext u
    cases u with
    | inl a =>
      rw [Function.comp_apply, negEmb_apply]
      rfl
    | inr j =>
      rw [Function.comp_apply, negEmb_apply]
      simp only [Sum.map_inr, Sum.elim_inr]
      exact hvc j
  have hv' : ∀ i : Fin (C.size + 1),
      v' i = true ↔ (C.negGate i).holds (Sum.elim x v') := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [hvl, C.negGate_last]
      simp [Gate.holds, hvc]
    | cast i =>
      rw [hvc, C.negGate_castSucc, Gate.holds_map, hcomp]
      exact hv i
  rw [C.negate.accepts_iff x v' hv', C.accepts_iff x v hv]
  show v' (Fin.last C.size) = true ↔ _
  rw [hvl]
  simp

theorem inTC0_compl {L : Set (List Bool)} (h : InTC0 L) : InTC0 Lᶜ := by
  obtain ⟨d, c, hC⟩ := h
  refine ⟨d + 1, c + 2, fun n => ?_⟩
  obtain ⟨C, hsize, hdepth, hacc⟩ := hC n
  refine ⟨C.negate, ?_, ?_, ?_⟩
  · show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    have h1 : n ^ c ≤ n ^ (c + 2) + 1 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        rcases c with _ | c <;> simp
      · have := Nat.pow_le_pow_right h (show c ≤ c + 2 by omega)
        omega
    omega
  · intro i
    have key : ∀ j : Fin (C.size + 1), C.negLevel j < d + 1 := by
      intro j
      induction j using Fin.lastCases with
      | last =>
        rw [C.negLevel_last]
        have := hdepth C.out
        omega
      | cast j =>
        rw [C.negLevel_castSucc]
        have := hdepth j
        omega
    exact key i
  · intro x
    rw [C.negate_accepts, hacc x]
    exact Iff.rfl

theorem main : Hypothesis → Result := by
  intro h L hL
  have := inTC0_compl (h _ hL)
  rwa [compl_compl] at this

theorem reverse : Result → Hypothesis := by
  intro h L hL
  have h1 : InTC0 Lᶜ := h Lᶜ (by rwa [compl_compl])
  have h2 := inTC0_compl h1
  rwa [compl_compl] at h2
