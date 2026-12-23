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
/-- Every language accepted by a deterministic finite automaton `M` over the binary
alphabet (the strings whose run from the start state ends in an accepting state)
has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (σ : Type) [Fintype σ] (M : DFA Bool σ),
    InTC0 {x : List Bool | x.foldl M.step M.start ∈ M.accept}

-- @@ Proof
/-- Tape symbol for an input bit. -/
abbrev bitSym (b : Bool) : TapeSym 0 := some (Sum.inl b)

/-- A machine that reads its input once from left to right, updating a state in
`Fin m` by `δ`, and halts on the first blank. -/
abbrev dfaNTM (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (A : Set (Fin m)) : NTM where
  states := m
  extra := 0
  start := s
  accepting := A
  trans := fun p a => {x | ∃ b : Bool, a = bitSym b ∧ x = (δ p b, a, Turing.Dir.right)}

theorem tape_head_cons (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (l : List Bool) :
    (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: l).map bitSym))).head = bitSym b := by
  rfl

theorem tape_next (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (l : List Bool) :
    Turing.Tape.move Turing.Dir.right
      (Turing.Tape.write (bitSym b)
        (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: l).map bitSym)))) =
    Turing.Tape.mk' (L.cons (bitSym b)) (Turing.ListBlank.mk (l.map bitSym)) := by
  rfl

theorem dfaNTM_step_iff (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (A : Set (Fin m))
    (p : Fin m) (T : Turing.Tape (TapeSym 0)) (b : Bool) (hT : T.head = bitSym b)
    (c : (dfaNTM m δ s A).Cfg) :
    (dfaNTM m δ s A).Step (p, T) c ↔
      c = (δ p b, Turing.Tape.move Turing.Dir.right (Turing.Tape.write (bitSym b) T)) := by
  constructor
  · rintro ⟨q, a, d, ⟨b', hb, he⟩, rfl⟩
    have hb' : T.head = bitSym b' := hb
    have hbb : b' = b := by
      rw [hT] at hb'
      simpa [bitSym] using hb'.symm
    subst hbb
    have he' : (q, a, d) = (δ p b', T.head, Turing.Dir.right) := he
    injection he' with h1 h2
    injection h2 with h3 h4
    subst h1
    subst h4
    subst h3
    rw [hT]
  · rintro rfl
    unfold NTM.Step
    refine ⟨δ p b, bitSym b, Turing.Dir.right, ?_, rfl⟩
    show ∃ b' : Bool, T.head = bitSym b' ∧
      (δ p b, bitSym b, Turing.Dir.right) = (δ p b', T.head, Turing.Dir.right)
    exact ⟨b, hT, by rw [hT]⟩

theorem dfaNTM_step_cons (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (A : Set (Fin m))
    (b : Bool) (l : List Bool) (p : Fin m) (L : Turing.ListBlank (TapeSym 0))
    (c : (dfaNTM m δ s A).Cfg) :
    (dfaNTM m δ s A).Step
      (p, Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: l).map bitSym))) c ↔
    c = (δ p b, Turing.Tape.mk' (L.cons (bitSym b)) (Turing.ListBlank.mk (l.map bitSym))) :=
  dfaNTM_step_iff m δ s A p _ b (tape_head_cons L b l) c

theorem dfaNTM_step_nil (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (A : Set (Fin m))
    (p : Fin m) (L : Turing.ListBlank (TapeSym 0)) (c : (dfaNTM m δ s A).Cfg) :
    ¬ (dfaNTM m δ s A).Step
      (p, Turing.Tape.mk' L (Turing.ListBlank.mk (([] : List Bool).map bitSym))) c := by
  rintro ⟨q, a, d, ⟨b', hb, -⟩, -⟩
  have hb' : (none : TapeSym 0) = bitSym b' := hb
  cases hb'

theorem dfaNTM_reach (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (A : Set (Fin m)) :
    ∀ (l : List Bool) (p : Fin m) (L : Turing.ListBlank (TapeSym 0)) (t : ℕ)
      (c : (dfaNTM m δ s A).Cfg),
      (dfaNTM m δ s A).Reach t
          (p, Turing.Tape.mk' L (Turing.ListBlank.mk (l.map bitSym))) c →
        t ≤ l.length ∧ ((∀ c', ¬ (dfaNTM m δ s A).Step c c') → c.1 = l.foldl δ p) := by
  intro l
  induction l with
  | nil =>
    intro p L t c h
    cases t with
    | zero =>
      simp only [NTM.Reach] at h
      subst h
      exact ⟨Nat.zero_le _, fun _ => rfl⟩
    | succ t =>
      simp only [NTM.Reach] at h
      obtain ⟨e, he, -⟩ := h
      exact absurd he (dfaNTM_step_nil m δ s A p L e)
  | cons b l ih =>
    intro p L t c h
    cases t with
    | zero =>
      simp only [NTM.Reach] at h
      subst h
      refine ⟨Nat.zero_le _, fun hno => ?_⟩
      exact absurd ((dfaNTM_step_cons m δ s A b l p L _).2 rfl) (hno _)
    | succ t =>
      simp only [NTM.Reach] at h
      obtain ⟨e, he, hr⟩ := h
      have he2 := (dfaNTM_step_cons m δ s A b l p L e).1 he
      subst he2
      obtain ⟨h1, h2⟩ := ih _ _ _ _ hr
      exact ⟨by simp only [List.length_cons]; omega, h2⟩

theorem dfaNTM_run (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (A : Set (Fin m)) :
    ∀ (l : List Bool) (p : Fin m) (L : Turing.ListBlank (TapeSym 0)),
      ∃ c : (dfaNTM m δ s A).Cfg,
        (dfaNTM m δ s A).Reach l.length
            (p, Turing.Tape.mk' L (Turing.ListBlank.mk (l.map bitSym))) c ∧
        (∀ c', ¬ (dfaNTM m δ s A).Step c c') ∧ c.1 = l.foldl δ p := by
  intro l
  induction l with
  | nil =>
    intro p L
    refine ⟨(p, Turing.Tape.mk' L (Turing.ListBlank.mk (([] : List Bool).map bitSym))), ?_,
      fun c' => dfaNTM_step_nil m δ s A p L c', rfl⟩
    simp only [List.length_nil, NTM.Reach]
  | cons b l ih =>
    intro p L
    obtain ⟨c, h1, h2, h3⟩ := ih (δ p b) (L.cons (bitSym b))
    refine ⟨c, ?_, h2, h3⟩
    simp only [List.length_cons, NTM.Reach]
    exact ⟨_, (dfaNTM_step_cons m δ s A b l p L _).2 rfl, h1⟩

theorem le_two_pow_aux (n : ℕ) : n ≤ 2 ^ (n ^ 1 + 1) := by
  rw [pow_one]
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hp : 0 < 2 ^ (k + 1) := by positivity
    rw [pow_succ]
    omega

theorem dfaNTM_nexp (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (A : Set (Fin m)) :
    InNEXP {x : List Bool | x.foldl δ s ∈ A} := by
  unfold InNEXP
  refine ⟨dfaNTM m δ s A, 1, fun x => ⟨fun t c h => ?_, ?_⟩⟩
  · have h' : (dfaNTM m δ s A).Reach t
        (s, Turing.Tape.mk' (Turing.ListBlank.mk ([] : List (TapeSym 0)))
          (Turing.ListBlank.mk (x.map bitSym))) c := h
    have ht := (dfaNTM_reach m δ s A x s _ t c h').1
    exact ht.trans (le_two_pow_aux x.length)
  · constructor
    · intro hx
      obtain ⟨c, h1, h2, h3⟩ :=
        dfaNTM_run m δ s A x s (Turing.ListBlank.mk ([] : List (TapeSym 0)))
      unfold NTM.Accepts
      refine ⟨x.length, c, h1, h2, ?_⟩
      show c.1 ∈ A
      rw [h3]
      exact hx
    · rintro ⟨t, c, h1, h2, h3⟩
      have h' : (dfaNTM m δ s A).Reach t
          (s, Turing.Tape.mk' (Turing.ListBlank.mk ([] : List (TapeSym 0)))
            (Turing.ListBlank.mk (x.map bitSym))) c := h1
      have hc := (dfaNTM_reach m δ s A x s _ t c h').2 h2
      show x.foldl δ s ∈ A
      rw [← hc]
      exact h3

theorem foldl_equiv {σ : Type} {m : ℕ} (e : σ ≃ Fin m) (f : σ → Bool → σ) :
    ∀ (l : List Bool) (p : σ),
      l.foldl (fun q b => e (f (e.symm q) b)) (e p) = e (l.foldl f p) := by
  intro l
  induction l with
  | nil => intro p; rfl
  | cons b l ih =>
    intro p
    simp only [List.foldl_cons, Equiv.symm_apply_apply]
    exact ih (f p b)

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro σ _ M
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have hN := dfaNTM_nexp n (fun q b => e (M.step (e.symm q) b)) (e M.start)
    {q : Fin n | e.symm q ∈ M.accept}
  have hset : {x : List Bool | x.foldl (fun q b => e (M.step (e.symm q) b)) (e M.start) ∈
      {q : Fin n | e.symm q ∈ M.accept}} =
      {x : List Bool | x.foldl M.step M.start ∈ M.accept} := by
    ext x
    show e.symm (x.foldl (fun q b => e (M.step (e.symm q) b)) (e M.start)) ∈ M.accept ↔
      x.foldl M.step M.start ∈ M.accept
    rw [foldl_equiv e M.step x M.start, Equiv.symm_apply_apply]
  rw [← hset]
  exact H _ hN
