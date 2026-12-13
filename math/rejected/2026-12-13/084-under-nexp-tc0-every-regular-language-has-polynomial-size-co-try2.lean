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
/-- The language of a deterministic finite automaton over `Bool` with states `Fin m`,
transition function `δ`, start state `q0` and accepting states `F`. -/
def DFALang (m : ℕ) (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m)) :
    Set (List Bool) :=
  {x | x.foldl δ q0 ∈ F}

/-- Every regular language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (m : ℕ) (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m)),
    InTC0 (DFALang m δ q0 F)

-- @@ Proof
def symB (b : Bool) : TapeSym 0 := some (Sum.inl b)

def dfaNTM (m : ℕ) (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m)) : NTM where
  states := m
  extra := 0
  start := q0
  accepting := F
  trans q a := {p | ∃ b : Bool, a = some (Sum.inl b) ∧ p = (δ q b, a, Turing.Dir.right)}

def tp (L : Turing.ListBlank (TapeSym 0)) (l : List Bool) : Turing.Tape (TapeSym 0) :=
  ⟨(l.map symB).headI, L, Turing.ListBlank.mk (l.map symB).tail⟩

def cfgOf {m : ℕ} (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m))
    (q : Fin m) (T : Turing.Tape (TapeSym 0)) : (dfaNTM m δ q0 F).Cfg := (q, T)

theorem step_nil {m : ℕ} (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m))
    (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (c' : (dfaNTM m δ q0 F).Cfg) :
    ¬ (dfaNTM m δ q0 F).Step (cfgOf δ q0 F q (tp L [])) c' := by
  rintro ⟨q', a, d, ⟨b, hb, -⟩, -⟩
  have h' : (none : TapeSym 0) = some (Sum.inl b) := hb
  cases h'

theorem step_cons {m : ℕ} (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m))
    (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (l : List Bool)
    (c' : (dfaNTM m δ q0 F).Cfg) :
    (dfaNTM m δ q0 F).Step (cfgOf δ q0 F q (tp L (b :: l))) c' ↔
      c' = cfgOf δ q0 F (δ q b) (tp (L.cons (symB b)) l) := by
  constructor
  · rintro ⟨q', a, d, ⟨b', hb, he⟩, rfl⟩
    have hb' : (some (Sum.inl b) : TapeSym 0) = some (Sum.inl b') := hb
    cases hb'
    cases he
    rfl
  · rintro rfl
    exact ⟨δ q b, symB b, Turing.Dir.right, ⟨b, rfl, rfl⟩, rfl⟩

theorem init_eq {m : ℕ} (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m))
    (x : List Bool) :
    (dfaNTM m δ q0 F).init x = cfgOf δ q0 F q0 (tp (Turing.ListBlank.mk []) x) := rfl

theorem reach_le {m : ℕ} (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m))
    (l : List Bool) : ∀ (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (t : ℕ)
    (c : (dfaNTM m δ q0 F).Cfg),
    (dfaNTM m δ q0 F).Reach t (cfgOf δ q0 F q (tp L l)) c → t ≤ l.length := by
  induction l with
  | nil =>
    intro q L t c h
    cases t with
    | zero => exact Nat.zero_le _
    | succ s =>
      obtain ⟨e, he, -⟩ := h
      exact absurd he (step_nil δ q0 F q L e)
  | cons b l ih =>
    intro q L t c h
    cases t with
    | zero => exact Nat.zero_le _
    | succ s =>
      obtain ⟨e, he, hr⟩ := h
      have he' := (step_cons δ q0 F q L b l e).1 he
      subst he'
      have h1 := ih (δ q b) (L.cons (symB b)) s c hr
      have h2 : (b :: l).length = l.length + 1 := rfl
      omega

theorem acc_iff {m : ℕ} (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m))
    (l : List Bool) : ∀ (q : Fin m) (L : Turing.ListBlank (TapeSym 0)),
    (∃ (t : ℕ) (c : (dfaNTM m δ q0 F).Cfg),
      (dfaNTM m δ q0 F).Reach t (cfgOf δ q0 F q (tp L l)) c ∧
      (∀ c' : (dfaNTM m δ q0 F).Cfg, ¬ (dfaNTM m δ q0 F).Step c c') ∧
      c.1 ∈ (dfaNTM m δ q0 F).accepting) ↔
    l.foldl δ q ∈ F := by
  induction l with
  | nil =>
    intro q L
    constructor
    · rintro ⟨t, c, hr, hh, hc⟩
      cases t with
      | zero =>
        have h0 : cfgOf δ q0 F q (tp L []) = c := hr
        subst h0
        exact hc
      | succ s =>
        obtain ⟨e, he, -⟩ := hr
        exact absurd he (step_nil δ q0 F q L e)
    · intro h
      exact ⟨0, cfgOf δ q0 F q (tp L []), rfl, step_nil δ q0 F q L, h⟩
  | cons b l ih =>
    intro q L
    refine Iff.trans ?_ (ih (δ q b) (L.cons (symB b)))
    constructor
    · rintro ⟨t, c, hr, hh, hc⟩
      cases t with
      | zero =>
        have h0 : cfgOf δ q0 F q (tp L (b :: l)) = c := hr
        subst h0
        exact absurd ((step_cons δ q0 F q L b l _).2 rfl) (hh _)
      | succ s =>
        obtain ⟨e, he, hr'⟩ := hr
        have he' := (step_cons δ q0 F q L b l e).1 he
        subst he'
        exact ⟨s, c, hr', hh, hc⟩
    · rintro ⟨t, c, hr, hh, hc⟩
      exact ⟨t + 1, c, ⟨_, (step_cons δ q0 F q L b l _).2 rfl, hr⟩, hh, hc⟩

theorem my_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem main : Hypothesis → Result := by
  intro hyp m δ q0 F
  apply hyp
  refine ⟨dfaNTM m δ q0 F, 1, fun x => ⟨?_, ?_⟩⟩
  · intro t c hr
    rw [init_eq] at hr
    have h1 := reach_le δ q0 F x q0 (Turing.ListBlank.mk []) t c hr
    have h2 := my_lt_two_pow x.length
    have h3 : 2 ^ (x.length ^ 1 + 1) = 2 ^ x.length * 2 := by
      rw [pow_one, pow_succ]
    omega
  · unfold NTM.Accepts
    rw [init_eq]
    exact (acc_iff δ q0 F x q0 (Turing.ListBlank.mk [])).symm
