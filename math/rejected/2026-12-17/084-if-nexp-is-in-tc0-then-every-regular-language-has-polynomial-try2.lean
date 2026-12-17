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
/-- The language of a deterministic finite automaton over the alphabet `Bool`
with states `Fin s`, transition `δ`, start state `q₀` and accepting set `F`. -/
def DFAAccepts {s : ℕ} (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s)) :
    Set (List Bool) :=
  {x | x.foldl δ q₀ ∈ F}

/-- Every regular language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (s : ℕ) (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s)),
    InTC0 (DFAAccepts δ q₀ F)

-- @@ Proof
/-- Encoding of an input bit on the tape. -/
def dEnc (b : Bool) : TapeSym 0 := some (Sum.inl b)

/-- The Turing machine simulating a DFA: read a bit, move right, update the state. -/
def dfaNTM {s : ℕ} (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s)) : NTM where
  states := s
  extra := 0
  start := q₀
  accepting := F
  trans q a :=
    match a with
    | some (Sum.inl b) => {(δ q b, some (Sum.inl b), Turing.Dir.right)}
    | _ => ∅

theorem dfa_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.succ_le_of_lt (by positivity)
    calc n + 1 ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih h1
      _ = 2 ^ (n + 1) := by rw [pow_succ, mul_two]

theorem dfa_mem_trans {s : ℕ} (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s))
    (q : Fin s) (a : TapeSym 0) (y : Fin s × TapeSym 0 × Turing.Dir) :
    y ∈ (dfaNTM δ q₀ F).trans q a ↔
      ∃ b : Bool, a = some (Sum.inl b) ∧ y = (δ q b, a, Turing.Dir.right) := by
  rcases a with _ | (b | e)
  · change y ∈ (∅ : Set (Fin s × TapeSym 0 × Turing.Dir)) ↔ _
    simp
  · change y ∈ ({(δ q b, some (Sum.inl b), Turing.Dir.right)} :
          Set (Fin s × TapeSym 0 × Turing.Dir)) ↔ _
    simp
  · exact e.elim0

theorem dfa_step_iff {s : ℕ} (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s))
    (q : Fin s) (T : Turing.Tape (TapeSym 0)) (c : Fin s × Turing.Tape (TapeSym 0)) :
    (dfaNTM δ q₀ F).Step (q, T) c ↔
      ∃ b : Bool, T.head = some (Sum.inl b) ∧
        c = (δ q b, Turing.Tape.move Turing.Dir.right T) := by
  unfold NTM.Step
  constructor
  · intro h
    obtain ⟨q', a, d, hmem, hc⟩ := h
    subst hc
    obtain ⟨b, hb, hx⟩ := (dfa_mem_trans δ q₀ F q T.head (q', a, d)).1 hmem
    obtain ⟨h1, h2⟩ := Prod.mk.inj hx
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    subst h1
    subst h3
    subst h4
    exact ⟨b, hb, rfl⟩
  · intro h
    obtain ⟨b, hb, hc⟩ := h
    subst hc
    exact ⟨δ q b, T.head, Turing.Dir.right,
      (dfa_mem_trans δ q₀ F q T.head _).2 ⟨b, hb, rfl⟩, rfl⟩

theorem dfa_head_cons (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (r : List Bool) :
    (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: r).map dEnc))).head = some (Sum.inl b) :=
  rfl

theorem dfa_head_nil (L : Turing.ListBlank (TapeSym 0)) :
    (Turing.Tape.mk' L (Turing.ListBlank.mk (([] : List Bool).map dEnc))).head = none :=
  rfl

theorem dfa_move_cons (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (r : List Bool) :
    Turing.Tape.move Turing.Dir.right
        (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: r).map dEnc))) =
      Turing.Tape.mk' (L.cons (dEnc b)) (Turing.ListBlank.mk (r.map dEnc)) :=
  rfl

theorem dfa_reach_inv {s : ℕ} (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s))
    (r : List Bool) : ∀ (q : Fin s) (L : Turing.ListBlank (TapeSym 0)) (t : ℕ)
    (c : Fin s × Turing.Tape (TapeSym 0)),
    (dfaNTM δ q₀ F).Reach t (q, Turing.Tape.mk' L (Turing.ListBlank.mk (r.map dEnc))) c →
    t ≤ r.length ∧ ((∀ c' : Fin s × Turing.Tape (TapeSym 0), ¬ (dfaNTM δ q₀ F).Step c c') →
      c.1 = r.foldl δ q) := by
  induction r with
  | nil =>
    intro q L t c h
    cases t with
    | zero =>
      simp only [NTM.Reach] at h
      subst h
      exact ⟨Nat.zero_le _, fun _ => rfl⟩
    | succ t =>
      simp only [NTM.Reach] at h
      obtain ⟨e, he, -⟩ := h
      obtain ⟨b, hb, -⟩ := (dfa_step_iff δ q₀ F q _ e).1 he
      exact absurd (hb.symm.trans (dfa_head_nil L)) (Option.some_ne_none _)
  | cons b r ih =>
    intro q L t c h
    cases t with
    | zero =>
      simp only [NTM.Reach] at h
      subst h
      refine ⟨Nat.zero_le _, fun hh => absurd ?_ (hh (δ q b, Turing.Tape.move Turing.Dir.right
        (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: r).map dEnc)))))⟩
      exact (dfa_step_iff δ q₀ F q
        (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: r).map dEnc))) _).2
        ⟨b, dfa_head_cons L b r, rfl⟩
    | succ t =>
      simp only [NTM.Reach] at h
      obtain ⟨e, he, hr⟩ := h
      obtain ⟨b', hb', rfl⟩ := (dfa_step_iff δ q₀ F q _ e).1 he
      have hbb : b' = b := by
        have h2 := hb'.symm.trans (dfa_head_cons L b r)
        simpa using h2
      subst hbb
      obtain ⟨h1, h2⟩ := ih (δ q b') (L.cons (dEnc b')) t c hr
      exact ⟨Nat.succ_le_succ h1, fun hh => h2 hh⟩

theorem dfa_reach_exists {s : ℕ} (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s))
    (r : List Bool) : ∀ (q : Fin s) (L : Turing.ListBlank (TapeSym 0)),
    ∃ c : Fin s × Turing.Tape (TapeSym 0),
      (dfaNTM δ q₀ F).Reach r.length
        (q, Turing.Tape.mk' L (Turing.ListBlank.mk (r.map dEnc))) c ∧
      (∀ c' : Fin s × Turing.Tape (TapeSym 0), ¬ (dfaNTM δ q₀ F).Step c c') ∧
      c.1 = r.foldl δ q := by
  induction r with
  | nil =>
    intro q L
    refine ⟨(q, Turing.Tape.mk' L (Turing.ListBlank.mk (([] : List Bool).map dEnc))),
      rfl, ?_, rfl⟩
    intro c' hc
    obtain ⟨b, hb, -⟩ := (dfa_step_iff δ q₀ F q _ c').1 hc
    exact absurd (hb.symm.trans (dfa_head_nil L)) (Option.some_ne_none _)
  | cons b r ih =>
    intro q L
    obtain ⟨c, h1, h2, h3⟩ := ih (δ q b) (L.cons (dEnc b))
    refine ⟨c, ?_, h2, h3⟩
    simp only [List.length_cons, NTM.Reach]
    refine ⟨(δ q b, Turing.Tape.move Turing.Dir.right
      (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: r).map dEnc)))), ?_, h1⟩
    exact (dfa_step_iff δ q₀ F q
      (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: r).map dEnc))) _).2
      ⟨b, dfa_head_cons L b r, rfl⟩

theorem dfa_inNEXP {s : ℕ} (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s)) :
    InNEXP (DFAAccepts δ q₀ F) := by
  unfold InNEXP
  refine ⟨dfaNTM δ q₀ F, 1, fun x => ⟨?_, ?_⟩⟩
  · intro t c h
    have h0 := (dfa_reach_inv δ q₀ F x q₀ (Turing.ListBlank.mk []) t c h).1
    have h1 : x.length ≤ x.length ^ 1 + 1 := by
      rw [pow_one]
      exact Nat.le_succ _
    exact le_trans h0 (le_trans h1 (dfa_le_two_pow _))
  · constructor
    · intro hx
      obtain ⟨c, h1, h2, h3⟩ := dfa_reach_exists δ q₀ F x q₀ (Turing.ListBlank.mk [])
      unfold NTM.Accepts
      refine ⟨x.length, c, h1, h2, ?_⟩
      show c.1 ∈ F
      rw [h3]
      exact hx
    · rintro ⟨t, c, hr, hh, hacc⟩
      have h := (dfa_reach_inv δ q₀ F x q₀ (Turing.ListBlank.mk []) t c hr).2 hh
      exact Eq.mp (congrArg (fun y : Fin s => y ∈ F) h) hacc

theorem main : Hypothesis → Result := by
  intro H s δ q₀ F
  exact H _ (dfa_inNEXP δ q₀ F)
