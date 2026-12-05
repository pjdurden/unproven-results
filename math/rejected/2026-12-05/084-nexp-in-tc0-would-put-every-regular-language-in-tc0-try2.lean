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
/-- Every regular language (given by a DFA over `Bool` with states `Fin m`)
has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)),
    InTC0 {x : List Bool | x.foldl δ s ∈ F}

-- @@ Proof
def enc (b : Bool) : TapeSym 0 := some (Sum.inl b)

def dfaTrans {m : ℕ} (δ : Fin m → Bool → Fin m) (q : Fin m) :
    TapeSym 0 → Set (Fin m × TapeSym 0 × Turing.Dir)
  | none => ∅
  | some (Sum.inl b) => {(δ q b, some (Sum.inl b), Turing.Dir.right)}
  | some (Sum.inr _) => ∅

def dfaNTM {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) : NTM where
  states := m
  extra := 0
  start := s
  accepting := F
  trans := dfaTrans δ

def cfg {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m))
    (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (l : List Bool) : (dfaNTM δ s F).Cfg :=
  (q, Turing.Tape.mk' L (Turing.ListBlank.mk (l.map enc)))

lemma tape_write_self {Γ : Type} [Inhabited Γ] (T : Turing.Tape Γ) : T.write T.head = T := by
  cases T; rfl

lemma le_two_pow' : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have h := le_two_pow' n
    have h1 : 0 < 2 ^ n := pow_pos (by norm_num) n
    rw [pow_succ]
    omega

lemma step_iff {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m))
    (q0 : Fin m) (T : Turing.Tape (TapeSym 0)) (c' : (dfaNTM δ s F).Cfg) :
    (dfaNTM δ s F).Step (q0, T) c' ↔
      ∃ b : Bool, T.head = enc b ∧ c' = (δ q0 b, Turing.Tape.move Turing.Dir.right T) := by
  unfold NTM.Step
  constructor
  · rintro ⟨q, a, d, hmem, rfl⟩
    have hmem' : (q, a, d) ∈ dfaTrans δ q0 T.head := hmem
    obtain ⟨hd, hh⟩ : ∃ hd, T.head = hd := ⟨_, rfl⟩
    rw [hh] at hmem'
    rcases hd with _ | (b | i)
    · have h0 : (q, a, d) ∈ (∅ : Set (Fin m × TapeSym 0 × Turing.Dir)) := hmem'
      exact ((Set.mem_empty_iff_false _).mp h0).elim
    · simp [dfaTrans] at hmem'
      obtain ⟨rfl, rfl, rfl⟩ := hmem'
      refine ⟨b, hh, ?_⟩
      have hw : T.write (some (Sum.inl b)) = T := by
        rw [← hh]
        exact tape_write_self T
      exact Prod.ext rfl (congrArg (Turing.Tape.move Turing.Dir.right) hw)
    · exact i.elim0
  · rintro ⟨b, hb, rfl⟩
    refine ⟨δ q0 b, enc b, Turing.Dir.right, ?_, ?_⟩
    · show (δ q0 b, enc b, Turing.Dir.right) ∈ dfaTrans δ q0 T.head
      rw [hb]
      exact Set.mem_singleton _
    · have hw : T.write (enc b) = T := by
        rw [← hb]
        exact tape_write_self T
      exact Prod.ext rfl (congrArg (Turing.Tape.move Turing.Dir.right) hw.symm)

lemma step_cfg_cons {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m))
    (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (l : List Bool)
    (c : (dfaNTM δ s F).Cfg) :
    (dfaNTM δ s F).Step (cfg δ s F q L (b :: l)) c ↔
      c = cfg δ s F (δ q b) (L.cons (enc b)) l := by
  refine (step_iff δ s F q
    (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: l).map enc))) c).trans ?_
  constructor
  · rintro ⟨b', hb, rfl⟩
    have h1 : enc b = enc b' := hb
    have hbb : b = b' := by simpa [enc] using h1
    subst hbb
    rfl
  · rintro rfl
    exact ⟨b, rfl, rfl⟩

lemma not_step_nil {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m))
    (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (c : (dfaNTM δ s F).Cfg) :
    ¬ (dfaNTM δ s F).Step (cfg δ s F q L []) c := by
  intro h
  obtain ⟨b, hb, -⟩ := (step_iff δ s F q
    (Turing.Tape.mk' L (Turing.ListBlank.mk (([] : List Bool).map enc))) c).1 h
  have h' : (none : TapeSym 0) = enc b := hb
  simp [enc] at h'

lemma reach_bound {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) :
    ∀ (l : List Bool) (q : Fin m) (L : Turing.ListBlank (TapeSym 0)) (t : ℕ)
      (c : (dfaNTM δ s F).Cfg),
      (dfaNTM δ s F).Reach t (cfg δ s F q L l) c →
        t ≤ l.length ∧ ((∀ c', ¬ (dfaNTM δ s F).Step c c') → c.1 = l.foldl δ q) := by
  intro l
  induction l with
  | nil =>
    intro q L t c h
    cases t with
    | zero =>
      have h' : cfg δ s F q L [] = c := h
      subst h'
      exact ⟨Nat.zero_le _, fun _ => rfl⟩
    | succ t =>
      obtain ⟨e, he, -⟩ : ∃ e, (dfaNTM δ s F).Step (cfg δ s F q L []) e ∧
          (dfaNTM δ s F).Reach t e c := h
      exact absurd he (not_step_nil δ s F q L e)
  | cons b l ih =>
    intro q L t c h
    cases t with
    | zero =>
      have h' : cfg δ s F q L (b :: l) = c := h
      subst h'
      refine ⟨Nat.zero_le _, fun hh => ?_⟩
      exact absurd ((step_cfg_cons δ s F q L b l _).2 rfl) (hh _)
    | succ t =>
      obtain ⟨e, he, hr⟩ : ∃ e, (dfaNTM δ s F).Step (cfg δ s F q L (b :: l)) e ∧
          (dfaNTM δ s F).Reach t e c := h
      rw [step_cfg_cons] at he
      subst he
      obtain ⟨h1, h2⟩ := ih _ _ _ _ hr
      refine ⟨?_, fun hh => ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [h2 hh, List.foldl_cons]

lemma reach_run {m : ℕ} (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) :
    ∀ (l : List Bool) (q : Fin m) (L : Turing.ListBlank (TapeSym 0)),
      ∃ L', (dfaNTM δ s F).Reach l.length (cfg δ s F q L l) (cfg δ s F (l.foldl δ q) L' [])
  | [], q, L => ⟨L, rfl⟩
  | b :: l, q, L => by
    obtain ⟨L', h⟩ := reach_run δ s F l (δ q b) (L.cons (enc b))
    refine ⟨L', ?_⟩
    show ∃ e, (dfaNTM δ s F).Step (cfg δ s F q L (b :: l)) e ∧
      (dfaNTM δ s F).Reach l.length e (cfg δ s F ((b :: l).foldl δ q) L' [])
    exact ⟨_, (step_cfg_cons δ s F q L b l _).2 rfl, h⟩

theorem main : Hypothesis → Result := by
  intro H
  unfold Result
  intro m δ s F
  apply H
  unfold InNEXP
  refine ⟨dfaNTM δ s F, 1, fun x => ⟨?_, ?_⟩⟩
  · intro t c h
    have h' : (dfaNTM δ s F).Reach t (cfg δ s F s (Turing.ListBlank.mk []) x) c := h
    have h1 := (reach_bound δ s F x s _ t c h').1
    have h2 : x.length ≤ 2 ^ x.length := le_two_pow' _
    have h3 : 2 ^ x.length ≤ 2 ^ (x.length ^ 1 + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [pow_one]; omega)
    exact le_trans h1 (le_trans h2 h3)
  · unfold NTM.Accepts
    constructor
    · intro hx
      obtain ⟨L', hr⟩ := reach_run δ s F x s (Turing.ListBlank.mk [])
      exact ⟨x.length, _, hr, fun c' => not_step_nil δ s F _ _ c', hx⟩
    · rintro ⟨t, c, h, hh, hacc⟩
      have h' : (dfaNTM δ s F).Reach t (cfg δ s F s (Turing.ListBlank.mk []) x) c := h
      have he := (reach_bound δ s F x s _ t c h').2 hh
      show x.foldl δ s ∈ F
      rw [← he]
      exact hacc
