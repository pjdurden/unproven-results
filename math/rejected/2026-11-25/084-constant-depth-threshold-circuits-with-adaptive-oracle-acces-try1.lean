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
/-- On input `x`, some computation path of `M` halts in state `q`. -/
def CanHalt (M : NTM) (x : List Bool) (q : Fin M.states) : Prop :=
  ∃ (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c ∧
    (∀ c' : M.Cfg, ¬ M.Step c c') ∧ c.1 = q

/-- All computation paths of `M` have at most exponential length. -/
def ExpClock (M : NTM) : Prop :=
  ∃ k : ℕ, ∀ (x : List Bool) (t : ℕ) (c : M.Cfg),
    M.Reach t (M.init x) c → t ≤ 2 ^ (x.length ^ k + k)

/-- Threshold gates together with oracle gates: `ask q l` sends the word read on
the list of wires `l` to the oracle, with question `q`. -/
inductive OGate (Q W : Type) : Type
  | plain (g : Gate W) : OGate Q W
  | ask (q : Q) (l : List W) : OGate Q W

/-- The wire `w` feeds the gate. -/
def OGate.Feeds {Q W : Type} (w : W) : OGate Q W → Prop
  | .plain g => w ∈ g.wires
  | .ask _ l => w ∈ l

/-- When a gate outputs true, with oracle `R`. -/
def OGate.holds {Q W : Type} (R : List Bool → Q → Prop) (u : W → Bool) :
    OGate Q W → Prop
  | .plain g => g.holds u
  | .ask q l => R (l.map u) q

/-- Acyclic threshold circuits with oracle gates. -/
structure OCircuit (Q : Type) (n : ℕ) where
  size : ℕ
  gate : Fin size → OGate Q (Fin n ⊕ Fin size)
  out : Fin size
  level : Fin size → ℕ
  level_lt : ∀ i j : Fin size, (gate i).Feeds (Sum.inr j) → level j < level i

/-- Acceptance of an oracle circuit relative to the oracle `R`. -/
def OCircuit.Accepts {Q : Type} {n : ℕ} (C : OCircuit Q n)
    (R : List Bool → Q → Prop) (x : Fin n → Bool) : Prop :=
  ∃ v : Fin C.size → Bool,
    (∀ i, v i = true ↔ (C.gate i).holds R (Sum.elim x v)) ∧ v C.out = true

/-- `L` has constant-depth, polynomial-size threshold circuits with oracle `R`,
whose queries have polynomial length. -/
def InOracleTC0 {Q : Type} (R : List Bool → Q → Prop) (L : Set (List Bool)) : Prop :=
  ∃ d c : ℕ, ∀ n : ℕ, ∃ C : OCircuit Q n,
    C.size ≤ n ^ c + c ∧ (∀ i, C.level i < d) ∧
    (∀ (i : Fin C.size) (q : Q) (l : List (Fin n ⊕ Fin C.size)),
      C.gate i = OGate.ask q l → l.length ≤ n ^ c + c) ∧
    ∀ x : Fin n → Bool, C.Accepts R x ↔ List.ofFn x ∈ L

/-- Adaptive oracle access to any nondeterministic exponential time machine adds
nothing to constant-depth polynomial-size threshold circuits. -/
def Result : Prop :=
  ∀ M : NTM, ExpClock M → ∀ L : Set (List Bool),
    InOracleTC0 (CanHalt M) L → InTC0 L

-- @@ Proof
def Gate.mapE {W W' : Type} (f : W ↪ W') : Gate W → Gate W'
  | .neg w => .neg (f w)
  | .conj S => .conj (S.map f)
  | .disj S => .disj (S.map f)
  | .thr k S => .thr k (S.map f)

theorem Gate.holds_mapE {W W' : Type} (f : W ↪ W') (u : W' → Bool) (g : Gate W) :
    (g.mapE f).holds u ↔ g.holds (fun w => u (f w)) := by
  cases g with
  | neg w => exact Iff.rfl
  | conj S =>
    show (∀ w ∈ S.map f, u w = true) ↔ (∀ w ∈ S, u (f w) = true)
    constructor
    · intro h w hw
      exact h (f w) (Finset.mem_map_of_mem f hw)
    · intro h w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw
      exact h a ha
  | disj S =>
    show (∃ w ∈ S.map f, u w = true) ↔ (∃ w ∈ S, u (f w) = true)
    constructor
    · rintro ⟨w, hw, hu⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw
      exact ⟨a, ha, hu⟩
    · rintro ⟨a, ha, hu⟩
      exact ⟨f a, Finset.mem_map_of_mem f ha, hu⟩
  | thr k S =>
    show k ≤ ((S.map f).filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => u (f w) = true)).card
    have e : (S.map f).filter (fun w => u w = true)
        = (S.filter (fun w => u (f w) = true)).map f := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hu⟩
        exact ⟨a, ⟨ha, hu⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hu⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, hu⟩
    rw [e, Finset.card_map]

theorem Gate.mem_wires_mapE {W W' : Type} (f : W ↪ W') (g : Gate W) (w' : W')
    (h : w' ∈ (g.mapE f).wires) : ∃ w, w ∈ g.wires ∧ f w = w' := by
  cases g with
  | neg w =>
    have h' : w' ∈ ({f w} : Finset W') := h
    exact ⟨w, Finset.mem_singleton_self w, (Finset.mem_singleton.1 h').symm⟩
  | conj S =>
    have h' : w' ∈ S.map f := h
    obtain ⟨a, ha, e⟩ := Finset.mem_map.1 h'
    exact ⟨a, ha, e⟩
  | disj S =>
    have h' : w' ∈ S.map f := h
    obtain ⟨a, ha, e⟩ := Finset.mem_map.1 h'
    exact ⟨a, ha, e⟩
  | thr k S =>
    have h' : w' ∈ S.map f := h
    obtain ⟨a, ha, e⟩ := Finset.mem_map.1 h'
    exact ⟨a, ha, e⟩

theorem Gate.holds_congr {W : Type} (g : Gate W) (u u' : W → Bool)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    have e : u w = u' w := h w (Finset.mem_singleton_self w)
    show u w = false ↔ u' w = false
    rw [e]
  | conj S =>
    have h' : ∀ w ∈ S, u w = u' w := h
    show (∀ w ∈ S, u w = true) ↔ (∀ w ∈ S, u' w = true)
    exact ⟨fun k w hw => (h' w hw).symm.trans (k w hw),
      fun k w hw => (h' w hw).trans (k w hw)⟩
  | disj S =>
    have h' : ∀ w ∈ S, u w = u' w := h
    show (∃ w ∈ S, u w = true) ↔ (∃ w ∈ S, u' w = true)
    constructor
    · rintro ⟨w, hw, k⟩
      exact ⟨w, hw, (h' w hw).symm.trans k⟩
    · rintro ⟨w, hw, k⟩
      exact ⟨w, hw, (h' w hw).trans k⟩
  | thr k S =>
    have h' : ∀ w ∈ S, u w = u' w := h
    have e : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h' w hw])
    show k ≤ (S.filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => u' w = true)).card
    rw [e]

def Consis {n : ℕ} {G : Type} (gate : G → Gate (Fin n ⊕ G)) (x : Fin n → Bool)
    (v : G → Bool) : Prop :=
  ∀ i, v i = true ↔ (gate i).holds (Sum.elim x v)

theorem cons_exists {n : ℕ} {G : Type} (gate : G → Gate (Fin n ⊕ G)) (level : G → ℕ)
    (hl : ∀ i j, Sum.inr j ∈ (gate i).wires → level j < level i)
    (x : Fin n → Bool) (B : ℕ) (hB : ∀ i, level i < B) :
    ∃ v : G → Bool, Consis gate x v := by
  classical
  have key : ∀ k : ℕ, ∃ v : G → Bool, ∀ i, level i < k →
      (v i = true ↔ (gate i).holds (Sum.elim x v)) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => false, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      have e0 : ∀ i, (decide ((gate i).holds (Sum.elim x v)) = true) ↔
          (gate i).holds (Sum.elim x v) := fun i => by simp
      refine ⟨fun i => decide ((gate i).holds (Sum.elim x v)), fun i hi => ?_⟩
      have e : (gate i).holds (Sum.elim x v) ↔ (gate i).holds
          (Sum.elim x (fun i => decide ((gate i).holds (Sum.elim x v)))) := by
        apply Gate.holds_congr
        intro w hw
        cases w with
        | inl a => rfl
        | inr j =>
          have hj : level j < k := by
            have := hl i j hw
            omega
          show v j = decide ((gate j).holds (Sum.elim x v))
          rw [Bool.eq_iff_iff]
          exact (hv j hj).trans (e0 j).symm
      exact (e0 i).trans e
  obtain ⟨v, hv⟩ := key B
  exact ⟨v, fun i => hv i (hB i)⟩

theorem cons_unique {n : ℕ} {G : Type} (gate : G → Gate (Fin n ⊕ G)) (level : G → ℕ)
    (hl : ∀ i j, Sum.inr j ∈ (gate i).wires → level j < level i)
    (x : Fin n → Bool) (v v' : G → Bool) (h : Consis gate x v) (h' : Consis gate x v') :
    ∀ i, v i = v' i := by
  have key : ∀ (k : ℕ) (i : G), level i < k → v i = v' i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      rw [Bool.eq_iff_iff]
      refine (h i).trans (Iff.trans ?_ (h' i).symm)
      apply Gate.holds_congr
      intro w hw
      cases w with
      | inl a => rfl
      | inr j =>
        have hj := hl i j hw
        exact ih j (by omega)
  exact fun i => key (level i + 1) i (Nat.lt_succ_self _)

theorem acc_iff {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (u : Fin C.size → Bool)
    (hu : Consis C.gate x u) : C.Accepts x ↔ u C.out = true := by
  constructor
  · rintro ⟨v, hv, ho⟩
    exact (cons_unique C.gate C.level C.level_lt x u v hu hv C.out).trans ho
  · intro ho
    exact ⟨u, hu, ho⟩

theorem OGate.holds_congr {Q W : Type} (R : List Bool → Q → Prop) (g : OGate Q W)
    (u u' : W → Bool) (h : ∀ w, g.Feeds w → u w = u' w) :
    g.holds R u ↔ g.holds R u' := by
  cases g with
  | plain g => exact Gate.holds_congr g u u' h
  | ask q l =>
    have e : l.map u = l.map u' := List.map_congr_left (fun w hw => h w hw)
    show R (l.map u) q ↔ R (l.map u') q
    rw [e]

theorem ocons_unique {Q : Type} {n : ℕ} (C : OCircuit Q n) (R : List Bool → Q → Prop)
    (x : Fin n → Bool) (v v' : Fin C.size → Bool)
    (h : ∀ i, v i = true ↔ (C.gate i).holds R (Sum.elim x v))
    (h' : ∀ i, v' i = true ↔ (C.gate i).holds R (Sum.elim x v')) :
    ∀ i, v i = v' i := by
  have key : ∀ (k : ℕ) (i : Fin C.size), C.level i < k → v i = v' i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      rw [Bool.eq_iff_iff]
      refine (h i).trans (Iff.trans ?_ (h' i).symm)
      apply OGate.holds_congr
      intro w hw
      cases w with
      | inl a => rfl
      | inr j =>
        have hj := C.level_lt i j hw
        exact ih j (by omega)
  exact fun i => key (C.level i + 1) i (Nat.lt_succ_self _)

def liftE {A G H : Type} (e : G ↪ H) : (A ⊕ G) ↪ (A ⊕ H) :=
  ⟨Sum.map id e, by
    rintro (a | a) (b | b) h
    · have h' : (Sum.inl a : A ⊕ H) = Sum.inl b := h
      exact congrArg Sum.inl (Sum.inl.inj h')
    · have h' : (Sum.inl a : A ⊕ H) = Sum.inr (e b) := h
      cases h'
    · have h' : (Sum.inr (e a) : A ⊕ H) = Sum.inl b := h
      cases h'
    · have h' : (Sum.inr (e a) : A ⊕ H) = Sum.inr (e b) := h
      exact congrArg Sum.inr (e.injective (Sum.inr.inj h'))⟩

theorem pack {n : ℕ} {G : Type} [Fintype G] (gate : G → Gate (Fin n ⊕ G)) (out : G)
    (level : G → ℕ) (hl : ∀ i j, Sum.inr j ∈ (gate i).wires → level j < level i) :
    ∃ C : ThrCircuit n, C.size = Fintype.card G ∧
      (∀ d, (∀ g, level g < d) → ∀ i, C.level i < d) ∧
      ∀ x : Fin n → Bool, C.Accepts x ↔
        ∃ v : G → Bool, Consis gate x v ∧ v out = true := by
  classical
  obtain ⟨e⟩ : Nonempty (G ≃ Fin (Fintype.card G)) := ⟨Fintype.equivFin G⟩
  refine ⟨{ size := Fintype.card G
            gate := fun i => (gate (e.symm i)).mapE (liftE e.toEmbedding)
            out := e out
            level := fun i => level (e.symm i)
            level_lt := ?_ }, rfl, ?_, ?_⟩
  · intro i j h
    obtain ⟨w, hw, hf⟩ := Gate.mem_wires_mapE _ _ _ h
    cases w with
    | inl a =>
      have h' : (Sum.inl a : Fin n ⊕ Fin (Fintype.card G)) = Sum.inr j := hf
      cases h'
    | inr g =>
      have h' : (Sum.inr (e g) : Fin n ⊕ Fin (Fintype.card G)) = Sum.inr j := hf
      have h2 : e g = j := Sum.inr.inj h'
      have h3 : e.symm j = g := by
        rw [← h2]
        exact e.symm_apply_apply g
      show level (e.symm j) < level (e.symm i)
      rw [h3]
      exact hl _ _ hw
  · intro d hd i
    exact hd (e.symm i)
  · intro x
    constructor
    · rintro ⟨v, hv, ho⟩
      refine ⟨fun g => v (e g), fun g => ?_, ho⟩
      have h : v (e g) = true ↔
          ((gate (e.symm (e g))).mapE (liftE e.toEmbedding)).holds (Sum.elim x v) :=
        hv (e g)
      rw [e.symm_apply_apply] at h
      refine (h.trans (Gate.holds_mapE _ _ _)).trans ?_
      apply Gate.holds_congr
      intro w _
      cases w <;> rfl
    · rintro ⟨v, hv, ho⟩
      refine ⟨fun i => v (e.symm i), fun i => ?_, ?_⟩
      · refine (hv (e.symm i)).trans (Iff.trans ?_ (Gate.holds_mapE _ _ _).symm)
        apply Gate.holds_congr
        intro w _
        cases w with
        | inl a => rfl
        | inr g => exact (congrArg v (e.symm_apply_apply g)).symm
      · show v (e.symm (e out)) = true
        rw [e.symm_apply_apply]
        exact ho

abbrev GG (s : ℕ) (p z : Fin s → ℕ) : Type :=
  Fin s ⊕ ((Σ i : Fin s, Fin (p i)) ⊕ (Σ i : Fin s, Fin (z i)))

def upE {n s : ℕ} (p z : Fin s → ℕ) : (Fin n ⊕ Fin s) ↪ (Fin n ⊕ GG s p z) :=
  liftE ⟨Sum.inl, Sum.inl_injective⟩

theorem up_inr {n s : ℕ} {p z : Fin s → ℕ} (w : Fin n ⊕ Fin s) (j : GG s p z)
    (h : upE p z w = Sum.inr j) : ∃ b, w = Sum.inr b ∧ j = Sum.inl b := by
  cases w with
  | inl b =>
    have h' : (Sum.inl b : Fin n ⊕ GG s p z) = Sum.inr j := h
    cases h'
  | inr b =>
    have h' : (Sum.inr (Sum.inl b) : Fin n ⊕ GG s p z) = Sum.inr j := h
    exact ⟨b, rfl, (Sum.inr.inj h').symm⟩

theorem sig_inj {s : ℕ} (p : Fin s → ℕ) (i : Fin s) (a b : Fin (p i))
    (h : (Sigma.mk i a : Σ i : Fin s, Fin (p i)) = Sigma.mk i b) : a = b := by
  first
    | exact eq_of_heq (Sigma.mk.inj h).2
    | (cases h; rfl)
    | simpa using h

def innE {n s : ℕ} (p z : Fin s → ℕ) (i : Fin s) :
    (Fin (p i) ⊕ Fin (z i)) ↪ (Fin n ⊕ GG s p z) :=
  ⟨fun w => Sum.elim
      (fun j => (Sum.inr (Sum.inr (Sum.inl ⟨i, j⟩)) : Fin n ⊕ GG s p z))
      (fun k => (Sum.inr (Sum.inr (Sum.inr ⟨i, k⟩)) : Fin n ⊕ GG s p z)) w, by
    rintro (a | a) (b | b) h
    · have h1 : (Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩)) : Fin n ⊕ GG s p z)
          = Sum.inr (Sum.inr (Sum.inl ⟨i, b⟩)) := h
      have h2 := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h1))
      exact congrArg Sum.inl (sig_inj p i a b h2)
    · have h1 : (Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩)) : Fin n ⊕ GG s p z)
          = Sum.inr (Sum.inr (Sum.inr ⟨i, b⟩)) := h
      cases (Sum.inr.inj (Sum.inr.inj h1))
    · have h1 : (Sum.inr (Sum.inr (Sum.inr ⟨i, a⟩)) : Fin n ⊕ GG s p z)
          = Sum.inr (Sum.inr (Sum.inl ⟨i, b⟩)) := h
      cases (Sum.inr.inj (Sum.inr.inj h1))
    · have h1 : (Sum.inr (Sum.inr (Sum.inr ⟨i, a⟩)) : Fin n ⊕ GG s p z)
          = Sum.inr (Sum.inr (Sum.inr ⟨i, b⟩)) := h
      have h2 := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h1))
      exact congrArg Sum.inr (sig_inj z i a b h2)⟩

def topGate {Q W W' : Type} (f : W ↪ W') (o : W') : OGate Q W → Gate W'
  | .plain g => g.mapE f
  | .ask _ _ => .conj {o}

abbrev GC {Q : Type} {n : ℕ} (C : OCircuit Q n)
    (a : Fin C.size → List (Fin n ⊕ Fin C.size))
    (D : ∀ i, ThrCircuit (a i).length) : Type :=
  GG C.size (fun i => (a i).length) (fun i => (D i).size)

def bigGate {Q : Type} {n : ℕ} (C : OCircuit Q n)
    (a : Fin C.size → List (Fin n ⊕ Fin C.size))
    (D : ∀ i, ThrCircuit (a i).length) : GC C a D → Gate (Fin n ⊕ GC C a D)
  | Sum.inl i => topGate (upE (fun i => (a i).length) (fun i => (D i).size))
      (Sum.inr (Sum.inr (Sum.inr ⟨i, (D i).out⟩))) (C.gate i)
  | Sum.inr (Sum.inl ⟨i, j⟩) =>
      Gate.conj {upE (fun i => (a i).length) (fun i => (D i).size) ((a i).get j)}
  | Sum.inr (Sum.inr ⟨i, k⟩) =>
      ((D i).gate k).mapE (innE (fun i => (a i).length) (fun i => (D i).size) i)

def bigLevel {Q : Type} {n : ℕ} (C : OCircuit Q n)
    (a : Fin C.size → List (Fin n ⊕ Fin C.size))
    (D : ∀ i, ThrCircuit (a i).length) (B : ℕ) : GC C a D → ℕ
  | Sum.inl i => C.level i * (B + 2) + (B + 1)
  | Sum.inr (Sum.inl ⟨i, _⟩) => C.level i * (B + 2)
  | Sum.inr (Sum.inr ⟨i, k⟩) => C.level i * (B + 2) + 1 + (D i).level k

theorem lev_step {a b : ℕ} (h : a < b) (B : ℕ) :
    a * (B + 2) + (B + 1) < b * (B + 2) := by
  have h1 : (a + 1) * (B + 2) ≤ b * (B + 2) := Nat.mul_le_mul_right _ h
  have h2 : (a + 1) * (B + 2) = a * (B + 2) + (B + 2) := Nat.succ_mul a (B + 2)
  rw [h2] at h1
  generalize a * (B + 2) = p at *
  generalize b * (B + 2) = r at *
  omega

theorem big_lt {Q : Type} {n : ℕ} (C : OCircuit Q n)
    (a : Fin C.size → List (Fin n ⊕ Fin C.size))
    (D : ∀ i, ThrCircuit (a i).length)
    (hw : ∀ i w, w ∈ a i → (C.gate i).Feeds w)
    (B : ℕ) (hB : ∀ i k, (D i).level k < B) :
    ∀ i j : GC C a D, Sum.inr j ∈ (bigGate C a D i).wires →
      bigLevel C a D B j < bigLevel C a D B i := by
  rintro (i | ⟨i, p⟩ | ⟨i, k⟩) j h
  · have h0 : Sum.inr j ∈ (topGate (upE (fun i => (a i).length) (fun i => (D i).size))
      (Sum.inr (Sum.inr (Sum.inr ⟨i, (D i).out⟩)) : Fin n ⊕ GC C a D)
      (C.gate i)).wires := h
    cases hg : C.gate i with
    | plain g =>
      rw [hg] at h0
      obtain ⟨w, hw', hf⟩ := Gate.mem_wires_mapE _ g _ h0
      obtain ⟨b, hb, rfl⟩ := up_inr _ _ hf
      rw [hb] at hw'
      have hlt : C.level b < C.level i := by
        apply C.level_lt i b
        rw [hg]
        exact hw'
      have := lev_step hlt B
      show C.level b * (B + 2) + (B + 1) < C.level i * (B + 2) + (B + 1)
      omega
    | ask q l =>
      rw [hg] at h0
      have h1 : Sum.inr j = (Sum.inr (Sum.inr (Sum.inr ⟨i, (D i).out⟩)) :
          Fin n ⊕ GC C a D) := Finset.mem_singleton.1 h0
      obtain rfl := Sum.inr.inj h1
      have := hB i (D i).out
      show C.level i * (B + 2) + 1 + (D i).level (D i).out
        < C.level i * (B + 2) + (B + 1)
      omega
  · have h1 : Sum.inr j = upE (fun i => (a i).length) (fun i => (D i).size)
        ((a i).get p) := Finset.mem_singleton.1 h
    have hm : (a i).get p ∈ a i := by
      first
        | exact List.get_mem _ _
        | simp
    obtain ⟨b, hb, rfl⟩ := up_inr _ _ h1.symm
    rw [hb] at hm
    have hlt : C.level b < C.level i := C.level_lt i b (hw i _ hm)
    exact lev_step hlt B
  · obtain ⟨w, hw', hf⟩ := Gate.mem_wires_mapE _ ((D i).gate k) _ h
    cases w with
    | inl b =>
      have hf' : (Sum.inr (Sum.inr (Sum.inl ⟨i, b⟩)) : Fin n ⊕ GC C a D)
          = Sum.inr j := hf
      obtain rfl := Sum.inr.inj hf'
      show C.level i * (B + 2) < C.level i * (B + 2) + 1 + (D i).level k
      omega
    | inr b =>
      have hf' : (Sum.inr (Sum.inr (Sum.inr ⟨i, b⟩)) : Fin n ⊕ GC C a D)
          = Sum.inr j := hf
      obtain rfl := Sum.inr.inj hf'
      have := (D i).level_lt k b hw'
      show C.level i * (B + 2) + 1 + (D i).level b
        < C.level i * (B + 2) + 1 + (D i).level k
      omega

theorem ofFn_get_map {W : Type} (U : W → Bool) (l : List W) :
    List.ofFn (fun p : Fin l.length => U (l.get p)) = l.map U := by
  first
    | (apply List.ext_getElem <;> simp)
    | (show List.ofFn (U ∘ l.get) = l.map U
       rw [← List.map_ofFn, List.ofFn_get])

theorem big_sem {Q : Type} {n : ℕ} (C : OCircuit Q n) (R : List Bool → Q → Prop)
    (a : Fin C.size → List (Fin n ⊕ Fin C.size))
    (D : ∀ i, ThrCircuit (a i).length)
    (A : Fin C.size → List Bool → Prop)
    (hD : ∀ i y, (D i).Accepts y ↔ A i (List.ofFn y))
    (ha : ∀ i q l, C.gate i = OGate.ask q l → a i = l ∧ ∀ w, A i w ↔ R w q)
    (x : Fin n → Bool) (v : GC C a D → Bool) (hv : Consis (bigGate C a D) x v) :
    ∀ i, v (Sum.inl i) = true ↔
      (C.gate i).holds R (Sum.elim x (fun i => v (Sum.inl i))) := by
  intro i
  have U : ∀ w, Sum.elim x v (upE (fun i => (a i).length) (fun i => (D i).size) w)
      = Sum.elim x (fun i => v (Sum.inl i)) w := by
    intro w
    cases w <;> rfl
  have hr : ∀ p : Fin (a i).length, v (Sum.inr (Sum.inl ⟨i, p⟩))
      = Sum.elim x (fun i => v (Sum.inl i)) ((a i).get p) := by
    intro p
    have h1 : v (Sum.inr (Sum.inl ⟨i, p⟩)) = true ↔
        ∀ w ∈ ({upE (fun i => (a i).length) (fun i => (D i).size) ((a i).get p)} :
          Finset (Fin n ⊕ GC C a D)), Sum.elim x v w = true :=
      hv (Sum.inr (Sum.inl ⟨i, p⟩))
    have h2 := U ((a i).get p)
    rw [Bool.eq_iff_iff]
    constructor
    · intro h
      exact h2.symm.trans (h1.1 h _ (Finset.mem_singleton_self _))
    · intro h
      refine h1.2 (fun w hw => ?_)
      rw [Finset.mem_singleton.1 hw]
      exact h2.trans h
  have hin : Consis (D i).gate
      (fun p : Fin (a i).length => v (Sum.inr (Sum.inl ⟨i, p⟩)))
      (fun k : Fin (D i).size => v (Sum.inr (Sum.inr ⟨i, k⟩))) := by
    intro k
    have h1 : v (Sum.inr (Sum.inr ⟨i, k⟩)) = true ↔
        (((D i).gate k).mapE
          (innE (fun i => (a i).length) (fun i => (D i).size) i)).holds
            (Sum.elim x v) := hv (Sum.inr (Sum.inr ⟨i, k⟩))
    refine (h1.trans (Gate.holds_mapE _ _ _)).trans ?_
    apply Gate.holds_congr
    intro w _
    cases w <;> rfl
  have hout : v (Sum.inr (Sum.inr ⟨i, (D i).out⟩)) = true ↔
      A i ((a i).map (Sum.elim x (fun i => v (Sum.inl i)))) := by
    have h1 : v (Sum.inr (Sum.inr ⟨i, (D i).out⟩)) = true ↔
        A i (List.ofFn (fun p : Fin (a i).length => v (Sum.inr (Sum.inl ⟨i, p⟩)))) :=
      (acc_iff (D i) _ _ hin).symm.trans (hD i _)
    have h2 : List.ofFn (fun p : Fin (a i).length => v (Sum.inr (Sum.inl ⟨i, p⟩)))
        = (a i).map (Sum.elim x (fun i => v (Sum.inl i))) :=
      (congrArg List.ofFn (funext hr)).trans (ofFn_get_map _ _)
    exact h1.trans (iff_of_eq (congrArg (A i) h2))
  have ht : v (Sum.inl i) = true ↔
      (topGate (upE (fun i => (a i).length) (fun i => (D i).size))
        (Sum.inr (Sum.inr (Sum.inr ⟨i, (D i).out⟩)) : Fin n ⊕ GC C a D)
        (C.gate i)).holds (Sum.elim x v) := hv (Sum.inl i)
  cases hg : C.gate i with
  | plain g =>
    rw [hg] at ht
    have ht' : v (Sum.inl i) = true ↔
        (g.mapE (upE (fun i => (a i).length) (fun i => (D i).size))).holds
          (Sum.elim x v) := ht
    exact (ht'.trans (Gate.holds_mapE _ _ _)).trans
      (Gate.holds_congr g _ (Sum.elim x (fun i => v (Sum.inl i))) (fun w _ => U w))
  | ask q l =>
    rw [hg] at ht
    have ht' : v (Sum.inl i) = true ↔
        ∀ w ∈ ({Sum.inr (Sum.inr (Sum.inr ⟨i, (D i).out⟩))} :
          Finset (Fin n ⊕ GC C a D)), Sum.elim x v w = true := ht
    have hs : v (Sum.inl i) = true ↔ v (Sum.inr (Sum.inr ⟨i, (D i).out⟩)) = true := by
      refine ht'.trans ⟨fun h => h _ (Finset.mem_singleton_self _), fun h w hw => ?_⟩
      rw [Finset.mem_singleton.1 hw]
      exact h
    obtain ⟨hl, hA⟩ := ha i q l hg
    exact (hs.trans hout).trans ((hA _).trans
      (iff_of_eq (congrArg (fun z : List (Fin n ⊕ Fin C.size) =>
        R (z.map (Sum.elim x (fun i => v (Sum.inl i)))) q) hl)))

theorem compileO {Q : Type} {n : ℕ} (C : OCircuit Q n) (R : List Bool → Q → Prop)
    (a : Fin C.size → List (Fin n ⊕ Fin C.size))
    (D : ∀ i, ThrCircuit (a i).length)
    (A : Fin C.size → List Bool → Prop)
    (hD : ∀ i y, (D i).Accepts y ↔ A i (List.ofFn y))
    (ha : ∀ i q l, C.gate i = OGate.ask q l → a i = l ∧ ∀ w, A i w ↔ R w q)
    (hw : ∀ i w, w ∈ a i → (C.gate i).Feeds w)
    (B : ℕ) (hB : ∀ i k, (D i).level k < B)
    (d : ℕ) (hd : ∀ i, C.level i < d) :
    ∃ E : ThrCircuit n,
      E.size = C.size + ((∑ i, (a i).length) + ∑ i, (D i).size) ∧
      (∀ i, E.level i < d * (B + 2)) ∧
      ∀ x, E.Accepts x ↔ C.Accepts R x := by
  obtain ⟨E, h1, h2, h3⟩ := pack (bigGate C a D) (Sum.inl C.out) (bigLevel C a D B)
    (big_lt C a D hw B hB)
  have hb : ∀ g, bigLevel C a D B g < d * (B + 2) := by
    rintro (i | ⟨i, p⟩ | ⟨i, k⟩)
    · exact lev_step (hd i) B
    · have h5 := lev_step (hd i) B
      show C.level i * (B + 2) < d * (B + 2)
      omega
    · have h5 := lev_step (hd i) B
      have h6 := hB i k
      show C.level i * (B + 2) + 1 + (D i).level k < d * (B + 2)
      omega
  refine ⟨E, ?_, h2 _ hb, fun x => (h3 x).trans ⟨?_, ?_⟩⟩
  · rw [h1]
    simp [GC, GG, Fintype.card_sum, Fintype.card_sigma]
  · rintro ⟨v, hv, ho⟩
    exact ⟨fun i => v (Sum.inl i), big_sem C R a D A hD ha x v hv, ho⟩
  · rintro ⟨u, hu, ho⟩
    obtain ⟨v, hv⟩ := cons_exists (bigGate C a D) (bigLevel C a D B)
      (big_lt C a D hw B hB) x _ hb
    refine ⟨v, hv, ?_⟩
    have h7 := ocons_unique C R x u (fun i => v (Sum.inl i)) hu
      (big_sem C R a D A hD ha x v hv) C.out
    exact h7.symm.trans ho

theorem poly_up (n c : ℕ) : n ^ c + c ≤ (n + 2) ^ (c + 1) := by
  have h0 : c < 2 ^ c := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.lt_two_pow_self c
      | exact Nat.lt_two_pow c
  have h1 : n ^ c ≤ (n + 2) ^ c := Nat.pow_le_pow_left (by omega) c
  have h2 : c ≤ (n + 2) ^ c :=
    le_trans (le_of_lt h0) (Nat.pow_le_pow_left (by omega) c)
  calc n ^ c + c ≤ (n + 2) ^ c + (n + 2) ^ c := Nat.add_le_add h1 h2
    _ = (n + 2) ^ c * 2 := (Nat.mul_two _).symm
    _ ≤ (n + 2) ^ c * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (n + 2) ^ (c + 1) := (pow_succ _ _).symm

theorem poly_down (n N : ℕ) :
    (n + 2) ^ N ≤ n ^ (2 * N + 3 ^ N) + (2 * N + 3 ^ N) := by
  by_cases h : 2 ≤ n
  · have h1 : n + 2 ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul_right n h]
    calc (n + 2) ^ N ≤ (n ^ 2) ^ N := Nat.pow_le_pow_left h1 N
      _ = n ^ (2 * N) := (pow_mul n 2 N).symm
      _ ≤ n ^ (2 * N + 3 ^ N) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      _ ≤ n ^ (2 * N + 3 ^ N) + (2 * N + 3 ^ N) := Nat.le_add_right _ _
  · have h1 : (n + 2) ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by omega) N
    calc (n + 2) ^ N ≤ 3 ^ N := h1
      _ ≤ 2 * N + 3 ^ N := Nat.le_add_left _ _
      _ ≤ n ^ (2 * N + 3 ^ N) + (2 * N + 3 ^ N) := Nat.le_add_left _ _

theorem sum_fin_le {s : ℕ} (f : Fin s → ℕ) (b : ℕ) (h : ∀ i, f i ≤ b) :
    ∑ i, f i ≤ s * b := by
  calc ∑ i, f i ≤ ∑ _i : Fin s, b := Finset.sum_le_sum (fun i _ => h i)
    _ = s * b := by simp

theorem inner_bound (S c e len cq sz : ℕ) (hS : 2 ≤ S) (hl : len ≤ S ^ (c + 1))
    (hsz : sz ≤ len ^ cq + cq) (he : cq + 1 ≤ e) : sz ≤ S ^ ((c + 2) * e) := by
  have h2 : 2 ≤ S ^ (c + 1) := by
    calc 2 ≤ S := hS
      _ = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : len + 2 ≤ S ^ (c + 2) := by
    calc len + 2 ≤ S ^ (c + 1) + S ^ (c + 1) := Nat.add_le_add hl h2
      _ = S ^ (c + 1) * 2 := (Nat.mul_two _).symm
      _ ≤ S ^ (c + 1) * S := Nat.mul_le_mul_left _ hS
      _ = S ^ (c + 2) := (pow_succ S (c + 1)).symm
  calc sz ≤ len ^ cq + cq := hsz
    _ ≤ (len + 2) ^ (cq + 1) := poly_up len cq
    _ ≤ (len + 2) ^ e := Nat.pow_le_pow_right (by omega) he
    _ ≤ (S ^ (c + 2)) ^ e := Nat.pow_le_pow_left h3 e
    _ = S ^ ((c + 2) * e) := (pow_mul S (c + 2) e).symm

theorem final_bound (S s c e X Y : ℕ) (hS : 2 ≤ S) (hs : s ≤ S ^ (c + 1))
    (hX : X ≤ s * S ^ (c + 1)) (hY : Y ≤ s * S ^ ((c + 2) * e)) :
    s + (X + Y) ≤ S ^ ((c + 1) + (((c + 2) + (c + 2) * e) + 1)) := by
  have one : 1 ≤ S ^ (c + 1) := Nat.one_le_pow _ _ (by omega)
  have a1 : 1 + S ^ (c + 1) ≤ S ^ (c + 2) := by
    calc 1 + S ^ (c + 1) ≤ S ^ (c + 1) + S ^ (c + 1) := Nat.add_le_add_right one _
      _ = S ^ (c + 1) * 2 := (Nat.mul_two _).symm
      _ ≤ S ^ (c + 1) * S := Nat.mul_le_mul_left _ hS
      _ = S ^ (c + 2) := (pow_succ S (c + 1)).symm
  have a2 : S ^ (c + 2) ≤ S ^ ((c + 2) + (c + 2) * e) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have a3 : S ^ ((c + 2) * e) ≤ S ^ ((c + 2) + (c + 2) * e) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  calc s + (X + Y) ≤ s + (s * S ^ (c + 1) + s * S ^ ((c + 2) * e)) :=
        Nat.add_le_add_left (Nat.add_le_add hX hY) _
    _ = s * ((1 + S ^ (c + 1)) + S ^ ((c + 2) * e)) := by
        generalize S ^ (c + 1) = p
        generalize S ^ ((c + 2) * e) = r
        ring
    _ ≤ S ^ (c + 1) * (S ^ ((c + 2) + (c + 2) * e) + S ^ ((c + 2) + (c + 2) * e)) :=
        Nat.mul_le_mul hs (Nat.add_le_add (a1.trans a2) a3)
    _ = S ^ (c + 1) * (S ^ ((c + 2) + (c + 2) * e) * 2) :=
        congrArg (fun z => S ^ (c + 1) * z) (Nat.mul_two _).symm
    _ ≤ S ^ (c + 1) * (S ^ ((c + 2) + (c + 2) * e) * S) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS)
    _ = S ^ (c + 1) * S ^ (((c + 2) + (c + 2) * e) + 1) :=
        congrArg (fun z => S ^ (c + 1) * z) (pow_succ S _).symm
    _ = S ^ ((c + 1) + (((c + 2) + (c + 2) * e) + 1)) := (pow_add S _ _).symm

abbrev NTM.setAcc (M : NTM) (S : Set (Fin M.states)) : NTM :=
  { states := M.states
    extra := M.extra
    start := M.start
    accepting := S
    trans := M.trans }

theorem reach_setAcc (M : NTM) (S : Set (Fin M.states)) :
    ∀ (t : ℕ) (c c' : M.Cfg), NTM.Reach (M.setAcc S) t c c' ↔ NTM.Reach M t c c' := by
  intro t
  induction t with
  | zero =>
    intro c c'
    exact Iff.rfl
  | succ t ih =>
    intro c c'
    constructor
    · rintro ⟨e, h1, h2⟩
      exact ⟨e, h1, (ih e c').1 h2⟩
    · rintro ⟨e, h1, h2⟩
      exact ⟨e, h1, (ih e c').2 h2⟩

theorem inNEXP_canHalt (M : NTM) (hM : ExpClock M) (q : Fin M.states) :
    InNEXP {x | CanHalt M x q} := by
  obtain ⟨k, hk⟩ := hM
  refine ⟨M.setAcc {q}, k, fun x =>
    ⟨fun t c h => hk x t c ((reach_setAcc M {q} t (M.init x) c).1 h), ?_⟩⟩
  constructor
  · rintro ⟨t, c, h1, h2, h3⟩
    exact ⟨t, c, (reach_setAcc M {q} t (M.init x) c).2 h1, h2, h3⟩
  · rintro ⟨t, c, h1, h2, h3⟩
    exact ⟨t, c, (reach_setAcc M {q} t (M.init x) c).1 h1, h2, h3⟩

def OGate.args {Q W : Type} : OGate Q W → List W
  | .plain _ => []
  | .ask _ l => l

def OGate.qOf {Q W : Type} (q0 : Q) : OGate Q W → Q
  | .plain _ => q0
  | .ask q _ => q

theorem OGate.feeds_of_args {Q W : Type} (g : OGate Q W) (w : W) (h : w ∈ g.args) :
    g.Feeds w := by
  cases g with
  | plain g =>
    have h' : w ∈ ([] : List W) := h
    simp at h'
  | ask q l => exact h

theorem main : Hypothesis → Result := by
  intro H M hM L hL
  obtain ⟨d, c, hL⟩ := hL
  have hT : ∀ q : Fin M.states, ∃ d c : ℕ, ∀ n : ℕ, ∃ C : ThrCircuit n,
      C.size ≤ n ^ c + c ∧ (∀ i, C.level i < d) ∧
      ∀ x : Fin n → Bool, C.Accepts x ↔ List.ofFn x ∈ {x | CanHalt M x q} :=
    fun q => H _ (inNEXP_canHalt M hM q)
  choose dq cq K hK1 hK2 hK3 using hT
  obtain ⟨B, hBq⟩ : ∃ B : ℕ, ∀ q, dq q ≤ B :=
    ⟨∑ q, dq q, fun q => Finset.single_le_sum (f := dq)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ q, cq q + 1 ≤ e :=
    ⟨∑ q, (cq q + 1), fun q => Finset.single_le_sum (f := fun q => cq q + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)⟩
  refine ⟨d * (B + 2),
    2 * ((c + 1) + (((c + 2) + (c + 2) * e) + 1))
      + 3 ^ ((c + 1) + (((c + 2) + (c + 2) * e) + 1)), fun n => ?_⟩
  obtain ⟨C, h1, h2, h3, h4⟩ := hL n
  have hlen : ∀ i, (C.gate i).args.length ≤ n ^ c + c := by
    intro i
    cases hg : C.gate i with
    | plain g => exact Nat.zero_le _
    | ask q l => exact h3 i q l hg
  have hA : ∀ i q l, C.gate i = OGate.ask q l →
      (C.gate i).args = l ∧
        ∀ w, CanHalt M w ((C.gate i).qOf M.start) ↔ CanHalt M w q := by
    intro i q l h
    have e1 : (C.gate i).args = l := congrArg OGate.args h
    have e2 : (C.gate i).qOf M.start = q := congrArg (OGate.qOf M.start) h
    exact ⟨e1, fun w => iff_of_eq (congrArg (fun z => CanHalt M w z) e2)⟩
  obtain ⟨E, g1, g2, g3⟩ := compileO C (CanHalt M) (fun i => (C.gate i).args)
    (fun i => K ((C.gate i).qOf M.start) (C.gate i).args.length)
    (fun i w => CanHalt M w ((C.gate i).qOf M.start))
    (fun i y => hK3 _ _ y) hA
    (fun i w hw => OGate.feeds_of_args (C.gate i) w hw) B
    (fun i k => lt_of_lt_of_le (hK2 _ _ k) (hBq _)) d h2
  refine ⟨E, ?_, g2, fun x => (g3 x).trans (h4 x)⟩
  have hS : 2 ≤ n + 2 := by omega
  have hs : C.size ≤ (n + 2) ^ (c + 1) := h1.trans (poly_up n c)
  have hl2 : ∀ i, (C.gate i).args.length ≤ (n + 2) ^ (c + 1) :=
    fun i => (hlen i).trans (poly_up n c)
  have hX := sum_fin_le (fun i => (C.gate i).args.length) _ hl2
  have hY := sum_fin_le
    (fun i => (K ((C.gate i).qOf M.start) (C.gate i).args.length).size)
    ((n + 2) ^ ((c + 2) * e))
    (fun i => inner_bound (n + 2) c e _ _ _ hS (hl2 i) (hK1 _ _) (he _))
  have hfin := final_bound (n + 2) C.size c e _ _ hS hs hX hY
  exact (le_of_eq g1).trans (hfin.trans (poly_down n _))

def accW (M : NTM) (n : ℕ) : Finset (Fin n ⊕ Fin (M.states + 1)) :=
  (Set.toFinite {w : Fin n ⊕ Fin (M.states + 1) |
    ∃ q : Fin M.states, q ∈ M.accepting ∧ w = Sum.inr q.castSucc}).toFinset

theorem mem_accW (M : NTM) (n : ℕ) (w : Fin n ⊕ Fin (M.states + 1)) :
    w ∈ accW M n ↔ ∃ q : Fin M.states, q ∈ M.accepting ∧ w = Sum.inr q.castSucc := by
  unfold accW
  rw [Set.Finite.mem_toFinset]
  exact Iff.rfl

def accG (M : NTM) (n : ℕ) (i : Fin (M.states + 1)) :
    OGate (Fin M.states) (Fin n ⊕ Fin (M.states + 1)) :=
  if h : i.val < M.states then
    OGate.ask ⟨i.val, h⟩ (List.ofFn (fun j : Fin n => Sum.inl j))
  else OGate.plain (Gate.disj (accW M n))

theorem accG_lt (M : NTM) (n : ℕ) (i : Fin (M.states + 1)) (h : i.val < M.states) :
    accG M n i = OGate.ask ⟨i.val, h⟩ (List.ofFn (fun j : Fin n => Sum.inl j)) :=
  dif_pos h

theorem accG_ge (M : NTM) (n : ℕ) (i : Fin (M.states + 1)) (h : ¬ i.val < M.states) :
    accG M n i = OGate.plain (Gate.disj (accW M n)) :=
  dif_neg h

def acceptC (M : NTM) (n : ℕ) : OCircuit (Fin M.states) n where
  size := M.states + 1
  gate := accG M n
  out := Fin.last M.states
  level := fun i => if i.val < M.states then 0 else 1
  level_lt := by
    intro i j hj
    by_cases h : i.val < M.states
    · rw [accG_lt M n i h] at hj
      have hj' : Sum.inr j ∈ List.ofFn
          (fun j : Fin n => (Sum.inl j : Fin n ⊕ Fin (M.states + 1))) := hj
      exfalso
      simp [List.mem_ofFn] at hj'
    · rw [accG_ge M n i h] at hj
      have hj' : Sum.inr j ∈ accW M n := hj
      obtain ⟨q, _, e⟩ := (mem_accW M n _).1 hj'
      have e2 : j = q.castSucc := Sum.inr.inj e
      have e3 : j.val < M.states := by
        rw [e2]
        exact q.isLt
      show (if j.val < M.states then 0 else 1) < (if i.val < M.states then 0 else 1)
      rw [if_neg h, if_pos e3]
      exact Nat.zero_lt_one

theorem acc_low (M : NTM) (n : ℕ) (R : List Bool → Fin M.states → Prop)
    (x : Fin n → Bool) (v : Fin (M.states + 1) → Bool)
    (i : Fin (M.states + 1)) (h : i.val < M.states) :
    (accG M n i).holds R (Sum.elim x v) ↔ R (List.ofFn x) ⟨i.val, h⟩ := by
  have hmap : (List.ofFn (fun j : Fin n =>
      (Sum.inl j : Fin n ⊕ Fin (M.states + 1)))).map (Sum.elim x v) = List.ofFn x := by
    first
      | (rw [List.map_ofFn]; rfl)
      | rw [List.map_ofFn]
      | (apply List.ext_getElem <;> simp)
  rw [accG_lt M n i h]
  exact iff_of_eq (congrArg (fun z => R z ⟨i.val, h⟩) hmap)

theorem acc_high (M : NTM) (n : ℕ) (R : List Bool → Fin M.states → Prop)
    (x : Fin n → Bool) (v : Fin (M.states + 1) → Bool)
    (i : Fin (M.states + 1)) (h : ¬ i.val < M.states) :
    (accG M n i).holds R (Sum.elim x v) ↔
      ∃ q : Fin M.states, q ∈ M.accepting ∧ v q.castSucc = true := by
  rw [accG_ge M n i h]
  constructor
  · rintro ⟨w, hw, hu⟩
    obtain ⟨q, hq, rfl⟩ := (mem_accW M n w).1 hw
    exact ⟨q, hq, hu⟩
  · rintro ⟨q, hq, hu⟩
    exact ⟨Sum.inr q.castSucc, (mem_accW M n _).2 ⟨q, hq, rfl⟩, hu⟩

theorem acceptC_accepts (M : NTM) (n : ℕ) (R : List Bool → Fin M.states → Prop)
    (x : Fin n → Bool) :
    (acceptC M n).Accepts R x ↔
      ∃ q : Fin M.states, q ∈ M.accepting ∧ R (List.ofFn x) q := by
  classical
  constructor
  · rintro ⟨v, hv, ho⟩
    have h1 := (hv (Fin.last M.states)).1 ho
    obtain ⟨q, hq, hvq⟩ :=
      (acc_high M n R x v (Fin.last M.states) (Nat.lt_irrefl M.states)).1 h1
    exact ⟨q, hq, (acc_low M n R x v q.castSucc q.isLt).1 ((hv q.castSucc).1 hvq)⟩
  · rintro ⟨q, hq, hR⟩
    obtain ⟨v, hlow, hhigh⟩ : ∃ v : Fin (M.states + 1) → Bool,
        (∀ (i : Fin (M.states + 1)) (h : i.val < M.states),
          v i = true ↔ R (List.ofFn x) ⟨i.val, h⟩) ∧
        (∀ i : Fin (M.states + 1), ¬ i.val < M.states → v i = true) :=
      ⟨fun i => if h : i.val < M.states then
          decide (R (List.ofFn x) ⟨i.val, h⟩) else true,
        fun i h => by simp [h], fun i h => by simp [h]⟩
    refine ⟨v, fun (i : Fin (M.states + 1)) => ?_,
      hhigh (Fin.last M.states) (Nat.lt_irrefl M.states)⟩
    by_cases h : i.val < M.states
    · exact (hlow i h).trans (acc_low M n R x v i h).symm
    · exact ⟨fun _ => (acc_high M n R x v i h).2
        ⟨q, hq, (hlow q.castSucc q.isLt).2 hR⟩, fun _ => hhigh i h⟩

theorem accepts_iff (M : NTM) (x : List Bool) :
    M.Accepts x ↔ ∃ q : Fin M.states, q ∈ M.accepting ∧ CanHalt M x q := by
  constructor
  · rintro ⟨t, c, h1, h2, h3⟩
    exact ⟨c.1, h3, t, c, h1, h2, rfl⟩
  · rintro ⟨q, hq, t, c, h1, h2, h3⟩
    refine ⟨t, c, h1, h2, ?_⟩
    rw [h3]
    exact hq

theorem self_le (n c : ℕ) : n ≤ n ^ (c + 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h]
    exact Nat.zero_le _
  · calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (c + 1) := Nat.pow_le_pow_right h (by omega)

theorem reverse : Result → Hypothesis := by
  intro H L hL
  obtain ⟨M, k, hM⟩ := hL
  apply H M ⟨k, fun x => (hM x).1⟩ L
  refine ⟨2, M.states + 1, fun n => ⟨acceptC M n, ?_, ?_, ?_, ?_⟩⟩
  · exact Nat.le_add_left _ _
  · intro i
    show (if i.val < M.states then 0 else 1) < 2
    split_ifs <;> omega
  · intro i q l hh
    by_cases h : i.val < M.states
    · have e : List.ofFn (fun j : Fin n => (Sum.inl j : Fin n ⊕ Fin (M.states + 1))) = l :=
        congrArg OGate.args ((accG_lt M n i h).symm.trans hh)
      have e2 : l.length = n := (congrArg List.length e).symm.trans (by simp)
      rw [e2]
      exact (self_le n M.states).trans (Nat.le_add_right _ _)
    · have hh' : (OGate.plain (Gate.disj (accW M n)) :
          OGate (Fin M.states) (Fin n ⊕ Fin (M.states + 1))) = OGate.ask q l :=
        (accG_ge M n i h).symm.trans hh
      cases hh'
  · intro x
    exact (acceptC_accepts M n (CanHalt M) x).trans
      ((accepts_iff M (List.ofFn x)).symm.trans (hM (List.ofFn x)).2.symm)
