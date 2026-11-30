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
/-- The language of a deterministic finite automaton with `m` states over `Bool`. -/
def dfaLang (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) :
    Set (List Bool) :=
  {x | x.foldl δ s ∈ F}

/-- Every regular language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)),
    InTC0 (dfaLang m δ s F)

-- @@ Proof
def dfaEnc (b : Bool) : TapeSym 0 := some (Sum.inl b)

def dfaTrans {m : ℕ} (δ : Fin m → Bool → Fin m) (q : Fin m) :
    TapeSym 0 → Set (Fin m × TapeSym 0 × Turing.Dir)
  | some (Sum.inl b) => {(δ q b, none, Turing.Dir.right)}
  | _ => ∅

abbrev dfaNTM {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) : NTM where
  states := m
  extra := 0
  start := s
  accepting := F
  trans := dfaTrans δ

def dfaTape (L : Turing.ListBlank (TapeSym 0)) (l : List Bool) : Turing.Tape (TapeSym 0) :=
  Turing.Tape.mk' L (Turing.ListBlank.mk (l.map dfaEnc))

theorem wild_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem reach_zero_iff (M : NTM) (c c' : M.Cfg) : M.Reach 0 c c' ↔ c = c' :=
  Iff.rfl

theorem reach_succ_iff (M : NTM) (t : ℕ) (c c' : M.Cfg) :
    M.Reach (t + 1) c c' ↔ ∃ e, M.Step c e ∧ M.Reach t e c' :=
  Iff.rfl

theorem init_eq {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m))
    (x : List Bool) :
    (dfaNTM δ s F).init x = (s, dfaTape (Turing.ListBlank.mk []) x) := rfl

theorem step_cons {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m))
    (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (l : List Bool)
    (c' : (dfaNTM δ s F).Cfg) :
    (dfaNTM δ s F).Step (q, dfaTape L (b :: l)) c' ↔
      c' = (δ q b, dfaTape (L.cons none) l) := by
  constructor
  · rintro ⟨q', a, d, h, rfl⟩
    have h' : ((q', a, d) : Fin m × TapeSym 0 × Turing.Dir) =
        (δ q b, (none : TapeSym 0), Turing.Dir.right) := h
    cases h'
    rfl
  · rintro rfl
    refine ⟨δ q b, none, Turing.Dir.right, ?_, rfl⟩
    show ((δ q b, (none : TapeSym 0), Turing.Dir.right) : Fin m × TapeSym 0 × Turing.Dir) =
      (δ q b, (none : TapeSym 0), Turing.Dir.right)
    rfl

theorem step_nil {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m))
    (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (c' : (dfaNTM δ s F).Cfg) :
    ¬ (dfaNTM δ s F).Step (q, dfaTape L []) c' := by
  rintro ⟨q', a, d, h, -⟩
  have h' : False := h
  exact h'

theorem reach_le {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) :
    ∀ (l : List Bool) (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (t : ℕ)
      (c : (dfaNTM δ s F).Cfg),
      (dfaNTM δ s F).Reach t (q, dfaTape L l) c → t ≤ l.length := by
  intro l
  induction l with
  | nil =>
    intro q L t c h
    cases t with
    | zero => exact Nat.zero_le _
    | succ t =>
      obtain ⟨e, he, -⟩ := (reach_succ_iff _ _ _ _).1 h
      exact absurd he (step_nil δ s F q L e)
  | cons b l ih =>
    intro q L t c h
    cases t with
    | zero => exact Nat.zero_le _
    | succ t =>
      obtain ⟨e, he, hr⟩ := (reach_succ_iff _ _ _ _).1 h
      rw [step_cons] at he
      subst he
      have := ih _ _ t c hr
      simp only [List.length_cons]
      omega

theorem reach_halt {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) :
    ∀ (l : List Bool) (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (t : ℕ)
      (c : (dfaNTM δ s F).Cfg),
      (dfaNTM δ s F).Reach t (q, dfaTape L l) c →
      (∀ c', ¬ (dfaNTM δ s F).Step c c') → c.1 = l.foldl δ q := by
  intro l
  induction l with
  | nil =>
    intro q L t c h hh
    cases t with
    | zero =>
      have hc := (reach_zero_iff _ _ _).1 h
      subst hc
      rfl
    | succ t =>
      obtain ⟨e, he, -⟩ := (reach_succ_iff _ _ _ _).1 h
      exact absurd he (step_nil δ s F q L e)
  | cons b l ih =>
    intro q L t c h hh
    cases t with
    | zero =>
      have hc := (reach_zero_iff _ _ _).1 h
      subst hc
      exact absurd ((step_cons δ s F q L b l _).2 rfl) (hh _)
    | succ t =>
      obtain ⟨e, he, hr⟩ := (reach_succ_iff _ _ _ _).1 h
      rw [step_cons] at he
      subst he
      exact ih _ _ t c hr hh

theorem reach_exists {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) :
    ∀ (l : List Bool) (q : Fin m) (L : Turing.ListBlank (TapeSym 0)),
      ∃ c : (dfaNTM δ s F).Cfg, (dfaNTM δ s F).Reach l.length (q, dfaTape L l) c ∧
        (∀ c', ¬ (dfaNTM δ s F).Step c c') ∧ c.1 = l.foldl δ q := by
  intro l
  induction l with
  | nil =>
    intro q L
    exact ⟨(q, dfaTape L []), (reach_zero_iff _ _ _).2 rfl,
      fun c' => step_nil δ s F q L c', rfl⟩
  | cons b l ih =>
    intro q L
    obtain ⟨c, hr, hh, hc⟩ := ih (δ q b) (L.cons none)
    refine ⟨c, ?_, hh, hc⟩
    exact (reach_succ_iff _ l.length _ _).2
      ⟨(δ q b, dfaTape (L.cons none) l), (step_cons δ s F q L b l _).2 rfl, hr⟩

theorem dfa_inNEXP {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) :
    InNEXP (dfaLang m δ s F) := by
  refine ⟨dfaNTM δ s F, 1, fun x => ⟨?_, ?_⟩⟩
  · intro t c h
    rw [init_eq] at h
    have h1 := reach_le δ s F x s _ t c h
    have h2 := wild_lt_two_pow x.length
    rw [pow_one, pow_succ]
    omega
  · constructor
    · intro hx
      obtain ⟨c, hr, hh, hc⟩ := reach_exists δ s F x s (Turing.ListBlank.mk [])
      refine ⟨x.length, c, ?_, hh, ?_⟩
      · rw [init_eq]; exact hr
      · show c.1 ∈ F
        rw [hc]; exact hx
    · rintro ⟨t, c, hr, hh, hacc⟩
      rw [init_eq] at hr
      have hc := reach_halt δ s F x s _ t c hr hh
      show x.foldl δ s ∈ F
      rw [← hc]; exact hacc

theorem main : Hypothesis → Result := by
  intro H m δ s F
  exact H _ (dfa_inNEXP δ s F)
