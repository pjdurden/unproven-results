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
/-- Every language recognised by a deterministic finite automaton over `Bool`
(states `Fin s`, start `q0`, transition `tr`, accepting set `F`) is in non-uniform TC0. -/
def Result : Prop :=
  ∀ (s : ℕ) (q0 : Fin s) (tr : Fin s → Bool → Fin s) (F : Set (Fin s)),
    InTC0 {x : List Bool | x.foldl tr q0 ∈ F}

-- @@ Proof
def bitSym (b : Bool) : TapeSym 0 := some (Sum.inl b)

def dfaTrans {s : ℕ} (tr : Fin s → Bool → Fin s) (q : Fin s) :
    TapeSym 0 → Set (Fin s × TapeSym 0 × Turing.Dir)
  | some (Sum.inl b) => {(tr q b, some (Sum.inl b), Turing.Dir.right)}
  | _ => ∅

def dfaTM (s : ℕ) (q0 : Fin s) (tr : Fin s → Bool → Fin s) (F : Set (Fin s)) : NTM where
  states := s
  extra := 0
  start := q0
  accepting := F
  trans := dfaTrans tr

def Good (y : List Bool) (T : Turing.Tape (TapeSym 0)) : Prop :=
  T.head = (y.map bitSym).headI ∧ T.right = Turing.ListBlank.mk (y.map bitSym).tail

theorem good_init (x : List Bool) :
    Good x (Turing.Tape.mk₁ (x.map (fun b => (some (Sum.inl b) : TapeSym 0)))) :=
  And.intro (Turing.ListBlank.head_mk _) (Turing.ListBlank.tail_mk _)

theorem good_cons (b : Bool) (y : List Bool) (T : Turing.Tape (TapeSym 0))
    (h : Good (b :: y) T) :
    T.head = bitSym b ∧
      Good y (Turing.Tape.move Turing.Dir.right (Turing.Tape.write (bitSym b) T)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  obtain ⟨hd, L, R⟩ := T
  have hR : R = Turing.ListBlank.mk (y.map bitSym) := h2
  subst hR
  refine And.intro ?_ ?_
  · exact Turing.ListBlank.head_mk (y.map bitSym)
  · exact Turing.ListBlank.tail_mk (y.map bitSym)

theorem step_nil (s : ℕ) (q0 : Fin s) (tr : Fin s → Bool → Fin s) (F : Set (Fin s))
    (q : Fin s) (T : Turing.Tape (TapeSym 0)) (hg : Good [] T)
    (e : (dfaTM s q0 tr F).Cfg) : ¬ (dfaTM s q0 tr F).Step (q, T) e := by
  rintro ⟨q', a, d, hmem, -⟩
  have hh : T.head = none := hg.1.trans rfl
  change (q', a, d) ∈ dfaTrans tr q T.head at hmem
  rw [hh] at hmem
  exact hmem

theorem step_cons (s : ℕ) (q0 : Fin s) (tr : Fin s → Bool → Fin s) (F : Set (Fin s))
    (q : Fin s) (T : Turing.Tape (TapeSym 0)) (b : Bool) (y : List Bool)
    (hg : Good (b :: y) T) (e : (dfaTM s q0 tr F).Cfg) :
    (dfaTM s q0 tr F).Step (q, T) e ↔
      e = (tr q b, Turing.Tape.move Turing.Dir.right (Turing.Tape.write (bitSym b) T)) := by
  have hh : T.head = bitSym b := hg.1
  constructor
  · rintro ⟨q', a, d, hmem, rfl⟩
    change (q', a, d) ∈ dfaTrans tr q T.head at hmem
    rw [hh] at hmem
    have h' : (q', a, d) = (tr q b, bitSym b, Turing.Dir.right) := hmem
    have h1 : q' = tr q b := congrArg Prod.fst h'
    have h2 : a = bitSym b := congrArg (fun p => p.2.1) h'
    have h3 : d = Turing.Dir.right := congrArg (fun p => p.2.2) h'
    subst h1
    subst h2
    subst h3
    rfl
  · rintro rfl
    refine ⟨tr q b, bitSym b, Turing.Dir.right, ?_, rfl⟩
    change (tr q b, bitSym b, Turing.Dir.right) ∈ dfaTrans tr q T.head
    rw [hh]
    exact Set.mem_singleton _

theorem reach_good (s : ℕ) (q0 : Fin s) (tr : Fin s → Bool → Fin s) (F : Set (Fin s))
    (y : List Bool) : ∀ (q : Fin s) (T : Turing.Tape (TapeSym 0)) (t : ℕ)
    (c : (dfaTM s q0 tr F).Cfg), Good y T → (dfaTM s q0 tr F).Reach t (q, T) c →
    t ≤ y.length ∧ ((∀ c', ¬ (dfaTM s q0 tr F).Step c c') → c.1 = y.foldl tr q) := by
  induction y with
  | nil =>
    intro q T t c hg hr
    cases t with
    | zero =>
      have hc : (q, T) = c := hr
      subst hc
      exact ⟨Nat.zero_le _, fun _ => rfl⟩
    | succ k =>
      obtain ⟨e, he, -⟩ := hr
      exact absurd he (step_nil s q0 tr F q T hg e)
  | cons b y ih =>
    intro q T t c hg hr
    cases t with
    | zero =>
      have hc : (q, T) = c := hr
      subst hc
      refine ⟨Nat.zero_le _, fun hhalt => ?_⟩
      exact absurd ((step_cons s q0 tr F q T b y hg _).2 rfl) (hhalt _)
    | succ k =>
      obtain ⟨e, he, hr'⟩ := hr
      rw [step_cons s q0 tr F q T b y hg e] at he
      subst he
      obtain ⟨h1, h2⟩ := ih (tr q b)
        (Turing.Tape.move Turing.Dir.right (Turing.Tape.write (bitSym b) T)) k c
        (good_cons b y T hg).2 hr'
      exact ⟨Nat.succ_le_succ h1, fun hh => h2 hh⟩

theorem reach_exists (s : ℕ) (q0 : Fin s) (tr : Fin s → Bool → Fin s) (F : Set (Fin s))
    (y : List Bool) : ∀ (q : Fin s) (T : Turing.Tape (TapeSym 0)), Good y T →
    ∃ c : (dfaTM s q0 tr F).Cfg, (dfaTM s q0 tr F).Reach y.length (q, T) c ∧
      (∀ c', ¬ (dfaTM s q0 tr F).Step c c') ∧ c.1 = y.foldl tr q := by
  induction y with
  | nil =>
    intro q T hg
    exact ⟨(q, T), rfl, fun c' => step_nil s q0 tr F q T hg c', rfl⟩
  | cons b y ih =>
    intro q T hg
    obtain ⟨c, hr, hh, hc⟩ := ih (tr q b)
      (Turing.Tape.move Turing.Dir.right (Turing.Tape.write (bitSym b) T))
      (good_cons b y T hg).2
    exact ⟨c, ⟨_, (step_cons s q0 tr F q T b y hg _).2 rfl, hr⟩, hh, hc⟩

theorem dfaTM_accepts (s : ℕ) (q0 : Fin s) (tr : Fin s → Bool → Fin s) (F : Set (Fin s))
    (x : List Bool) : (dfaTM s q0 tr F).Accepts x ↔ x.foldl tr q0 ∈ F := by
  constructor
  · rintro ⟨t, c, hr, hh, hF⟩
    have this := (reach_good s q0 tr F x q0 _ t c (good_init x) hr).2 hh
    rw [this] at hF
    exact hF
  · intro hx
    obtain ⟨c, hr, hh, hc⟩ := reach_exists s q0 tr F x q0 _ (good_init x)
    refine ⟨x.length, c, hr, hh, ?_⟩
    change c.1 ∈ F
    rw [hc]
    exact hx

theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h2 : 0 < 2 ^ m := by positivity
    rw [pow_succ]
    omega

theorem dfa_nexp (s : ℕ) (q0 : Fin s) (tr : Fin s → Bool → Fin s) (F : Set (Fin s)) :
    InNEXP {x : List Bool | x.foldl tr q0 ∈ F} := by
  refine ⟨dfaTM s q0 tr F, 1, fun x => ⟨?_, ?_⟩⟩
  · intro t c hr
    have ht := (reach_good s q0 tr F x q0 _ t c (good_init x) hr).1
    have h1 := le_two_pow (x.length ^ 1 + 1)
    have h2 : x.length ≤ x.length ^ 1 + 1 := by
      rw [pow_one]
      omega
    exact le_trans ht (le_trans h2 h1)
  · exact (dfaTM_accepts s q0 tr F x).symm

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro s q0 tr F
  exact hyp _ (dfa_nexp s q0 tr F)
