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
/-- Every regular language (accepted by a finite automaton on bits) has
polynomial-size, constant-depth threshold circuits. -/
def Result : Prop := ∀ (m : ℕ) (M : DFA Bool (Fin m)), InTC0 M.accepts

-- @@ Proof
abbrev enc (b : Bool) : TapeSym 0 := some (Sum.inl b)

def dfaTrans {m : ℕ} (M : DFA Bool (Fin m)) :
    Fin m → TapeSym 0 → Set (Fin m × TapeSym 0 × Turing.Dir)
  | q, some (Sum.inl b) => {(M.step q b, some (Sum.inl b), Turing.Dir.right)}
  | _, some (Sum.inr _) => ∅
  | _, none => ∅

abbrev dfaNTM {m : ℕ} (M : DFA Bool (Fin m)) : NTM where
  states := m
  extra := 0
  start := M.start
  accepting := M.accept
  trans := dfaTrans M

theorem my_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have h := my_lt_two_pow n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

theorem step_nil {m : ℕ} (M : DFA Bool (Fin m)) (q : Fin m)
    (L : Turing.ListBlank (TapeSym 0)) (e : (dfaNTM M).Cfg) :
    ¬ (dfaNTM M).Step (q, Turing.Tape.mk' L (Turing.ListBlank.mk [])) e := by
  rintro ⟨q', a, d, hmem, -⟩
  have hmem' : (q', a, d) ∈ dfaTrans M q none := hmem
  first
    | simp [dfaTrans] at hmem'
    | exact hmem'

theorem step_cons {m : ℕ} (M : DFA Bool (Fin m)) (b : Bool) (l : List Bool) (q : Fin m)
    (L : Turing.ListBlank (TapeSym 0)) (e : (dfaNTM M).Cfg) :
    (dfaNTM M).Step (q, Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: l).map enc))) e ↔
      e = (M.step q b, Turing.Tape.mk' (L.cons (enc b)) (Turing.ListBlank.mk (l.map enc))) := by
  constructor
  · rintro ⟨q', a, d, hmem, rfl⟩
    have hmem' : (q', a, d) ∈ dfaTrans M q (some (Sum.inl b)) := hmem
    simp only [dfaTrans, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
    obtain ⟨rfl, rfl, rfl⟩ := hmem'
    first
      | rfl
      | simp [Turing.Tape.move, Turing.Tape.write, Turing.Tape.mk',
          Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk]
  · rintro rfl
    unfold NTM.Step
    refine ⟨M.step q b, some (Sum.inl b), Turing.Dir.right, ?_, ?_⟩
    · show (M.step q b, some (Sum.inl b), Turing.Dir.right) ∈ dfaTrans M q (some (Sum.inl b))
      simp [dfaTrans]
    · first
        | rfl
        | simp [Turing.Tape.move, Turing.Tape.write, Turing.Tape.mk',
            Turing.ListBlank.head_mk, Turing.ListBlank.tail_mk]

theorem dfa_reach {m : ℕ} (M : DFA Bool (Fin m)) : ∀ (l : List Bool) (q : Fin m)
    (L : Turing.ListBlank (TapeSym 0)) (t : ℕ) (c : (dfaNTM M).Cfg),
    (dfaNTM M).Reach t (q, Turing.Tape.mk' L (Turing.ListBlank.mk (l.map enc))) c →
    t ≤ l.length ∧
      ((∀ c' : (dfaNTM M).Cfg, ¬ (dfaNTM M).Step c c') → c.1 = M.evalFrom q l) := by
  intro l
  induction l with
  | nil =>
    intro q L t c h
    cases t with
    | zero =>
      simp only [NTM.Reach] at h
      subst h
      exact ⟨le_refl _, fun _ => rfl⟩
    | succ s =>
      simp only [NTM.Reach] at h
      obtain ⟨e, he, -⟩ := h
      exact absurd he (step_nil M q L e)
  | cons b l ih =>
    intro q L t c h
    cases t with
    | zero =>
      simp only [NTM.Reach] at h
      subst h
      exact ⟨Nat.zero_le _, fun hc => absurd ((step_cons M b l q L _).2 rfl) (hc _)⟩
    | succ s =>
      simp only [NTM.Reach] at h
      obtain ⟨e, he, hr⟩ := h
      have he' := (step_cons M b l q L e).1 he
      subst he'
      obtain ⟨h1, h2⟩ := ih (M.step q b) (L.cons (enc b)) s c hr
      refine ⟨?_, fun hc => ?_⟩
      · simp only [List.length_cons]
        omega
      · first
          | exact h2 hc
          | (rw [DFA.evalFrom_cons]; exact h2 hc)
          | simpa [DFA.evalFrom] using h2 hc

theorem dfa_run {m : ℕ} (M : DFA Bool (Fin m)) : ∀ (l : List Bool) (q : Fin m)
    (L : Turing.ListBlank (TapeSym 0)), ∃ c : (dfaNTM M).Cfg,
    (dfaNTM M).Reach l.length (q, Turing.Tape.mk' L (Turing.ListBlank.mk (l.map enc))) c ∧
    (∀ c' : (dfaNTM M).Cfg, ¬ (dfaNTM M).Step c c') ∧ c.1 = M.evalFrom q l := by
  intro l
  induction l with
  | nil =>
    intro q L
    refine ⟨(q, Turing.Tape.mk' L (Turing.ListBlank.mk ([].map enc))), ?_,
      fun c' => step_nil M q L c', rfl⟩
    simp [NTM.Reach]
  | cons b l ih =>
    intro q L
    obtain ⟨c, h1, h2, h3⟩ := ih (M.step q b) (L.cons (enc b))
    refine ⟨c, ?_, h2, ?_⟩
    · first
        | (simp only [List.length_cons, NTM.Reach]
           exact ⟨_, (step_cons M b l q L _).2 rfl, h1⟩)
        | (show ∃ e, (dfaNTM M).Step _ e ∧ (dfaNTM M).Reach l.length e c
           exact ⟨_, (step_cons M b l q L _).2 rfl, h1⟩)
    · first
        | exact h3
        | (rw [DFA.evalFrom_cons]; exact h3)
        | simpa [DFA.evalFrom] using h3

theorem dfa_nexp {m : ℕ} (M : DFA Bool (Fin m)) : InNEXP M.accepts := by
  refine ⟨dfaNTM M, 1, fun x => ⟨fun t c h => ?_, ?_⟩⟩
  · have h1 := (dfa_reach M x M.start (Turing.ListBlank.mk []) t c h).1
    have h2 := my_lt_two_pow (x.length + 1)
    have h3 : x.length ^ 1 = x.length := pow_one _
    rw [h3]
    omega
  · constructor
    · intro hx
      obtain ⟨c, h1, h2, h3⟩ := dfa_run M x M.start (Turing.ListBlank.mk [])
      unfold NTM.Accepts
      refine ⟨x.length, c, h1, h2, ?_⟩
      show c.1 ∈ M.accept
      rw [h3]
      first
        | exact hx
        | exact (DFA.mem_accepts M).1 hx
        | simpa [DFA.mem_accepts] using hx
    · rintro ⟨t, c, h1, h2, h3⟩
      have h4 := (dfa_reach M x M.start (Turing.ListBlank.mk []) t c h1).2 h2
      have h5 : M.evalFrom M.start x ∈ M.accept := by
        rw [← h4]
        exact h3
      first
        | exact h5
        | exact (DFA.mem_accepts M).2 h5
        | simpa [DFA.mem_accepts] using h5

theorem main : Hypothesis → Result := by
  intro hyp m M
  exact hyp _ (dfa_nexp M)
