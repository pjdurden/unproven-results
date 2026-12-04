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
/-- Every language recognized by a deterministic finite automaton over `Bool`
(every regular language) has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (σ : Type) [Fintype σ] (M : DFA Bool σ),
    InTC0 {x : List Bool | M.eval x ∈ M.accept}

-- @@ Proof
theorem reach_zero' (M : NTM) (c c' : M.Cfg) : M.Reach 0 c c' ↔ c = c' := Iff.rfl

theorem reach_succ' (M : NTM) (t : ℕ) (c c' : M.Cfg) :
    M.Reach (t + 1) c c' ↔ ∃ e : M.Cfg, M.Step c e ∧ M.Reach t e c' := Iff.rfl

def dfaTrans {σ : Type} [Fintype σ] (M : DFA Bool σ) (q : Fin (Fintype.card σ)) :
    TapeSym 0 → Set (Fin (Fintype.card σ) × TapeSym 0 × Turing.Dir)
  | some (Sum.inl b) =>
      {(Fintype.equivFin σ (M.step ((Fintype.equivFin σ).symm q) b),
        some (Sum.inl b), Turing.Dir.right)}
  | _ => ∅

def dfaNTM {σ : Type} [Fintype σ] (M : DFA Bool σ) : NTM where
  states := Fintype.card σ
  extra := 0
  start := Fintype.equivFin σ M.start
  accepting := {q | (Fintype.equivFin σ).symm q ∈ M.accept}
  trans := dfaTrans M

def cfgOf {σ : Type} [Fintype σ] (M : DFA Bool σ) (q : σ)
    (L : Turing.ListBlank (TapeSym 0)) (l : List Bool) : (dfaNTM M).Cfg :=
  (Fintype.equivFin σ q,
    Turing.Tape.mk' L (Turing.ListBlank.mk (l.map (fun b => (some (Sum.inl b) : TapeSym 0)))))

theorem step_cons {σ : Type} [Fintype σ] (M : DFA Bool σ) (q : σ)
    (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (l : List Bool) (c' : (dfaNTM M).Cfg) :
    (dfaNTM M).Step (cfgOf M q L (b :: l)) c' ↔
      c' = cfgOf M (M.step q b) (L.cons (some (Sum.inl b))) l := by
  have htr : (dfaNTM M).trans (cfgOf M q L (b :: l)).1 (cfgOf M q L (b :: l)).2.head
      = {(Fintype.equivFin σ (M.step q b), some (Sum.inl b), Turing.Dir.right)} := by
    show dfaTrans M (Fintype.equivFin σ q) (some (Sum.inl b)) = _
    simp only [dfaTrans, Equiv.symm_apply_apply]
    try rfl
  unfold NTM.Step
  constructor
  · rintro ⟨q', a, d, hmem, rfl⟩
    rw [htr] at hmem
    have h2 := Set.mem_singleton_iff.mp hmem
    injection h2 with h3 h4
    injection h4 with h5 h6
    subst h3
    subst h5
    subst h6
    rfl
  · intro h
    subst h
    refine ⟨Fintype.equivFin σ (M.step q b), some (Sum.inl b), Turing.Dir.right, ?_, rfl⟩
    rw [htr]
    exact Set.mem_singleton_iff.mpr rfl

theorem step_nil {σ : Type} [Fintype σ] (M : DFA Bool σ) (q : σ)
    (L : Turing.ListBlank (TapeSym 0)) (c' : (dfaNTM M).Cfg) :
    ¬ (dfaNTM M).Step (cfgOf M q L []) c' := by
  unfold NTM.Step
  rintro ⟨q', a, d, hmem, -⟩
  have h0 : (dfaNTM M).trans (cfgOf M q L []).1 (cfgOf M q L []).2.head = ∅ := rfl
  rw [h0] at hmem
  exact (Set.mem_empty_iff_false _).1 hmem

theorem reach_cfg {σ : Type} [Fintype σ] (M : DFA Bool σ) (l : List Bool) :
    ∀ (q : σ) (L : Turing.ListBlank (TapeSym 0)) (t : ℕ) (c' : (dfaNTM M).Cfg),
      (dfaNTM M).Reach t (cfgOf M q L l) c' →
      t ≤ l.length ∧ ∃ L', c' = cfgOf M (M.evalFrom q (l.take t)) L' (l.drop t) := by
  induction l with
  | nil =>
    intro q L t c' h
    cases t with
    | zero =>
      rw [reach_zero'] at h
      exact ⟨Nat.zero_le _, L, h.symm⟩
    | succ t =>
      rw [reach_succ'] at h
      obtain ⟨c1, h1, -⟩ := h
      exact absurd h1 (step_nil M q L c1)
  | cons b l ih =>
    intro q L t c' h
    cases t with
    | zero =>
      rw [reach_zero'] at h
      exact ⟨Nat.zero_le _, L, h.symm⟩
    | succ t =>
      rw [reach_succ'] at h
      obtain ⟨c1, h1, hr⟩ := h
      rw [step_cons] at h1
      subst h1
      obtain ⟨ht, L', hc⟩ := ih _ _ t c' hr
      refine ⟨by simp only [List.length_cons]; omega, L', ?_⟩
      rw [hc]
      rfl

theorem run {σ : Type} [Fintype σ] (M : DFA Bool σ) (l : List Bool) :
    ∀ (q : σ) (L : Turing.ListBlank (TapeSym 0)), ∃ L',
      (dfaNTM M).Reach l.length (cfgOf M q L l) (cfgOf M (M.evalFrom q l) L' []) := by
  induction l with
  | nil =>
    intro q L
    refine ⟨L, ?_⟩
    show (dfaNTM M).Reach 0 _ _
    rw [reach_zero']
    rfl
  | cons b l ih =>
    intro q L
    obtain ⟨L', h⟩ := ih (M.step q b) (L.cons (some (Sum.inl b)))
    refine ⟨L', ?_⟩
    rw [List.length_cons, reach_succ']
    exact ⟨_, (step_cons M q L b l _).2 rfl, h⟩

theorem le_two_pow (n : ℕ) : n ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : 0 < 2 ^ (n + 1) := by positivity
    rw [pow_succ]
    omega

theorem accepts_iff {σ : Type} [Fintype σ] (M : DFA Bool σ) (x : List Bool) :
    (dfaNTM M).Accepts x ↔ M.eval x ∈ M.accept := by
  have hinit : (dfaNTM M).init x = cfgOf M M.start (Turing.ListBlank.mk []) x := rfl
  unfold NTM.Accepts
  rw [hinit]
  constructor
  · rintro ⟨t, c, hr, hhalt, hacc⟩
    obtain ⟨ht, L', rfl⟩ := reach_cfg M x M.start _ t c hr
    have htx : t = x.length := by
      by_contra hne
      have hlt : t < x.length := lt_of_le_of_ne ht hne
      obtain ⟨b, rest, hdrop⟩ : ∃ b rest, x.drop t = b :: rest := by
        cases h : x.drop t with
        | nil =>
          have h2 := congrArg List.length h
          simp only [List.length_drop, List.length_nil] at h2
          omega
        | cons b rest => exact ⟨b, rest, rfl⟩
      rw [hdrop] at hhalt
      exact hhalt _ ((step_cons M _ _ b rest _).2 rfl)
    subst htx
    have h1 : (Fintype.equivFin σ).symm
        (Fintype.equivFin σ (M.evalFrom M.start (x.take x.length))) ∈ M.accept := hacc
    rw [Equiv.symm_apply_apply] at h1
    have h2 : x.take x.length = x := by simp
    rw [h2] at h1
    exact h1
  · intro hacc
    obtain ⟨L', hr⟩ := run M x M.start (Turing.ListBlank.mk [])
    refine ⟨x.length, _, hr, fun c' => step_nil M _ _ c', ?_⟩
    show (Fintype.equivFin σ).symm (Fintype.equivFin σ (M.evalFrom M.start x)) ∈ M.accept
    rw [Equiv.symm_apply_apply]
    exact hacc

theorem main : Hypothesis → Result := by
  intro H σ _ M
  apply H
  refine ⟨dfaNTM M, 1, fun x => ⟨?_, ?_⟩⟩
  · intro t c h
    have hinit : (dfaNTM M).init x = cfgOf M M.start (Turing.ListBlank.mk []) x := rfl
    rw [hinit] at h
    have ht := (reach_cfg M x M.start _ t c h).1
    rw [pow_one]
    exact ht.trans (le_two_pow _)
  · show M.eval x ∈ M.accept ↔ _
    exact (accepts_iff M x).symm
