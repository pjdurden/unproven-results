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
/-- The language over bits recognized by a DFA with states `Fin m`. -/
def dfaLang {m : ℕ} (M : DFA Bool (Fin m)) : Set (List Bool) :=
  {x | M.evalFrom M.start x ∈ M.accept}

/-- Every regular language over bits is in non-uniform TC0. -/
def Result : Prop :=
  ∀ (m : ℕ) (M : DFA Bool (Fin m)), InTC0 (dfaLang M)

-- @@ Proof
/-- The head cell followed by the right half of a tape. -/
def tproj {Γ : Type} [Inhabited Γ] (T : Turing.Tape Γ) : Turing.ListBlank Γ :=
  Turing.ListBlank.cons T.head T.right

theorem tproj_mk₁ {Γ : Type} [Inhabited Γ] (l : List Γ) :
    tproj (Turing.Tape.mk₁ l) = Turing.ListBlank.mk l := by
  show Turing.ListBlank.cons (Turing.ListBlank.mk l).head (Turing.ListBlank.mk l).tail
      = Turing.ListBlank.mk l
  exact Turing.ListBlank.cons_head_tail _

theorem tproj_move_right {Γ : Type} [Inhabited Γ] (a : Γ) (T : Turing.Tape Γ) :
    tproj (Turing.Tape.move Turing.Dir.right (Turing.Tape.write a T)) = T.right := by
  rcases T with ⟨h, L, R⟩
  exact Turing.ListBlank.cons_head_tail R

theorem head_of_tproj {Γ : Type} [Inhabited Γ] {T : Turing.Tape Γ} {y : Γ} {l : List Γ}
    (h : tproj T = Turing.ListBlank.mk (y :: l)) :
    T.head = y ∧ T.right = Turing.ListBlank.mk l := by
  rw [← Turing.ListBlank.cons_mk] at h
  have h1 := congrArg Turing.ListBlank.head h
  have h2 := congrArg Turing.ListBlank.tail h
  simp only [tproj, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

theorem head_of_tproj_nil {Γ : Type} [Inhabited Γ] {T : Turing.Tape Γ}
    (h : tproj T = Turing.ListBlank.mk []) : T.head = default := by
  have h1 := congrArg Turing.ListBlank.head h
  simpa [tproj, Turing.ListBlank.head_mk] using h1

theorem reach_zero (N : NTM) (c c' : N.Cfg) : N.Reach 0 c c' ↔ c = c' := Iff.rfl

theorem reach_succ (N : NTM) (t : ℕ) (c c' : N.Cfg) :
    N.Reach (t + 1) c c' ↔ ∃ e, N.Step c e ∧ N.Reach t e c' := Iff.rfl

theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

/-- The one-pass machine simulating a DFA. -/
def dfaNTM {m : ℕ} (M : DFA Bool (Fin m)) : NTM where
  states := m
  extra := 0
  start := M.start
  accepting := M.accept
  trans q a :=
    match a with
    | some (Sum.inl b) => {(M.step q b, some (Sum.inl b), Turing.Dir.right)}
    | _ => ∅

def sym {m : ℕ} (M : DFA Bool (Fin m)) (b : Bool) : TapeSym (dfaNTM M).extra :=
  some (Sum.inl b)

def nxt {m : ℕ} (M : DFA Bool (Fin m)) (q : Fin (dfaNTM M).states) (b : Bool) :
    Fin (dfaNTM M).states :=
  M.step q b

theorem trans_sym {m : ℕ} (M : DFA Bool (Fin m)) (q : Fin (dfaNTM M).states) (b : Bool) :
    (dfaNTM M).trans q (sym M b) = {(nxt M q b, sym M b, Turing.Dir.right)} := rfl

theorem init_tproj {m : ℕ} (M : DFA Bool (Fin m)) (x : List Bool) :
    tproj ((dfaNTM M).init x).2 = Turing.ListBlank.mk (x.map (sym M)) := by
  exact tproj_mk₁ (x.map (sym M))

theorem halt_of_nil {m : ℕ} (M : DFA Bool (Fin m)) (c : (dfaNTM M).Cfg)
    (hc : tproj c.2 = Turing.ListBlank.mk []) : ∀ c', ¬ (dfaNTM M).Step c c' := by
  intro c' hs
  unfold NTM.Step at hs
  obtain ⟨q, a, d, hmem, -⟩ := hs
  rw [head_of_tproj_nil hc] at hmem
  have h2 : (q, a, d) ∈
      (∅ : Set (Fin (dfaNTM M).states × TapeSym (dfaNTM M).extra × Turing.Dir)) := hmem
  simp at h2

theorem step_cons {m : ℕ} (M : DFA Bool (Fin m)) (c : (dfaNTM M).Cfg) (b : Bool)
    (l : List Bool) (hc : tproj c.2 = Turing.ListBlank.mk ((b :: l).map (sym M))) :
    (dfaNTM M).Step c (nxt M c.1 b,
        Turing.Tape.move Turing.Dir.right (Turing.Tape.write (sym M b) c.2)) ∧
      tproj (Turing.Tape.move Turing.Dir.right (Turing.Tape.write (sym M b) c.2))
        = Turing.ListBlank.mk (l.map (sym M)) := by
  rw [List.map_cons] at hc
  obtain ⟨hh, hr⟩ := head_of_tproj hc
  refine ⟨?_, ?_⟩
  · unfold NTM.Step
    refine ⟨nxt M c.1 b, sym M b, Turing.Dir.right, ?_, rfl⟩
    rw [hh, trans_sym]
    exact Set.mem_singleton _
  · rw [tproj_move_right]
    exact hr

theorem step_det {m : ℕ} (M : DFA Bool (Fin m)) (c : (dfaNTM M).Cfg) (b : Bool)
    (l : List Bool) (hc : tproj c.2 = Turing.ListBlank.mk ((b :: l).map (sym M)))
    (e : (dfaNTM M).Cfg) (hs : (dfaNTM M).Step c e) :
    e = (nxt M c.1 b,
        Turing.Tape.move Turing.Dir.right (Turing.Tape.write (sym M b) c.2)) := by
  rw [List.map_cons] at hc
  have hh := (head_of_tproj hc).1
  unfold NTM.Step at hs
  obtain ⟨q, a, d, hmem, rfl⟩ := hs
  rw [hh, trans_sym] at hmem
  have h' : (q, a, d) = (nxt M c.1 b, sym M b, Turing.Dir.right) := hmem
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  rfl

theorem reach_sound {m : ℕ} (M : DFA Bool (Fin m)) (t : ℕ) :
    ∀ (l : List Bool) (c c' : (dfaNTM M).Cfg),
      tproj c.2 = Turing.ListBlank.mk (l.map (sym M)) → (dfaNTM M).Reach t c c' →
      ∃ u v : List Bool, l = u ++ v ∧ u.length = t ∧ c'.1 = M.evalFrom c.1 u ∧
        tproj c'.2 = Turing.ListBlank.mk (v.map (sym M)) := by
  induction t with
  | zero =>
    intro l c c' hc hr
    have hcc := (reach_zero _ c c').1 hr
    subst hcc
    exact ⟨[], l, rfl, rfl, rfl, hc⟩
  | succ t ih =>
    intro l c c' hc hr
    obtain ⟨e, hs, hr'⟩ := (reach_succ _ t c c').1 hr
    cases l with
    | nil => exact absurd hs (halt_of_nil M c (by simpa using hc) e)
    | cons b l =>
      have he := step_det M c b l hc e hs
      subst he
      obtain ⟨-, hproj⟩ := step_cons M c b l hc
      obtain ⟨u, v, h1, h2, h3, h4⟩ := ih l _ c' hproj hr'
      exact ⟨b :: u, v, by simp [h1], by simp [h2], h3, h4⟩

theorem reach_complete {m : ℕ} (M : DFA Bool (Fin m)) (l : List Bool) :
    ∀ c : (dfaNTM M).Cfg, tproj c.2 = Turing.ListBlank.mk (l.map (sym M)) →
      ∃ c', (dfaNTM M).Reach l.length c c' ∧ c'.1 = M.evalFrom c.1 l ∧
        tproj c'.2 = Turing.ListBlank.mk [] := by
  induction l with
  | nil =>
    intro c hc
    refine ⟨c, ?_, rfl, by simpa using hc⟩
    rw [List.length_nil, reach_zero]
  | cons b l ih =>
    intro c hc
    obtain ⟨hstep, hproj⟩ := step_cons M c b l hc
    obtain ⟨c', h1, h2, h3⟩ := ih (nxt M c.1 b,
      Turing.Tape.move Turing.Dir.right (Turing.Tape.write (sym M b) c.2)) hproj
    refine ⟨c', ?_, h2, h3⟩
    rw [List.length_cons, reach_succ]
    exact ⟨_, hstep, h1⟩

theorem dfa_inNEXP {m : ℕ} (M : DFA Bool (Fin m)) : InNEXP (dfaLang M) := by
  unfold InNEXP
  refine ⟨dfaNTM M, 1, fun x => ⟨?_, ?_⟩⟩
  · intro t c hr
    obtain ⟨u, v, h1, h2, -, -⟩ := reach_sound M t x _ c (init_tproj M x) hr
    have h3 := congrArg List.length h1
    rw [List.length_append] at h3
    have ht : t ≤ x.length := by omega
    have hx : x.length < 2 ^ x.length := lt_two_pow' _
    have hp : 2 ^ x.length ≤ 2 ^ (x.length ^ 1 + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [pow_one]; omega)
    exact le_trans ht (le_trans hx.le hp)
  · constructor
    · intro hx
      obtain ⟨c', h1, h2, h3⟩ := reach_complete M x _ (init_tproj M x)
      unfold NTM.Accepts
      refine ⟨x.length, c', h1, halt_of_nil M c' h3, ?_⟩
      have h5 : c'.1 = M.evalFrom M.start x := h2
      show c'.1 ∈ M.accept
      rw [h5]
      exact hx
    · intro h
      unfold NTM.Accepts at h
      obtain ⟨t, c, hr, hhalt, hacc⟩ := h
      obtain ⟨u, v, h1, -, h3, h4⟩ := reach_sound M t x _ c (init_tproj M x) hr
      cases v with
      | nil =>
        rw [List.append_nil] at h1
        rw [← h1] at h3
        have h5 : M.evalFrom M.start x = c.1 := h3.symm
        show M.evalFrom M.start x ∈ M.accept
        rw [h5]
        exact hacc
      | cons b v => exact absurd (step_cons M c b v h4).1 (hhalt _)

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro m M
  exact H _ (dfa_inNEXP M)
