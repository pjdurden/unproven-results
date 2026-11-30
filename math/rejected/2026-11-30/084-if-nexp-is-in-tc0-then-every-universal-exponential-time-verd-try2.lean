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
/-- Every halting computation of `M` on input `x` ends in a state from `A`. -/
def NTM.AllHaltIn (M : NTM) (A : Set (Fin M.states)) (x : List Bool) : Prop :=
  ∀ (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c → (∀ c' : M.Cfg, ¬ M.Step c c') → c.1 ∈ A

/-- For every exponential-time NTM and every set of states `A`, the inputs on which
all halting computations end in `A` form a language with polynomial-size
constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (M : NTM) (k : ℕ) (A : Set (Fin M.states)),
    (∀ (x : List Bool) (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c →
        t ≤ 2 ^ (x.length ^ k + k)) →
    InTC0 {x | M.AllHaltIn A x}

-- @@ Proof
/-- Same machine, different accepting set. -/
def NTM.withAcc (M : NTM) (A : Set (Fin M.states)) : NTM :=
  { states := M.states, extra := M.extra, start := M.start, accepting := A, trans := M.trans }

theorem NTM.reach_withAcc (M : NTM) (A : Set (Fin M.states)) (t : ℕ) :
    ∀ c c' : M.Cfg, (M.withAcc A).Reach t c c' ↔ M.Reach t c c' := by
  induction t with
  | zero => intro c c'; exact Iff.rfl
  | succ t ih => intro c c'; exact exists_congr fun e => and_congr Iff.rfl (ih e c')

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem Gate.holds_congr {W : Type} (g : Gate W) (u u' : W → Bool)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    show (u w = false) ↔ (u' w = false)
    rw [h w (Finset.mem_singleton_self w)]
  | conj S =>
    show (∀ w ∈ S, u w = true) ↔ ∀ w ∈ S, u' w = true
    constructor
    · intro H w hw
      rw [← h w hw]
      exact H w hw
    · intro H w hw
      rw [h w hw]
      exact H w hw
  | disj S =>
    show (∃ w ∈ S, u w = true) ↔ ∃ w ∈ S, u' w = true
    constructor
    · rintro ⟨w, hw, H⟩
      exact ⟨w, hw, by rw [← h w hw]; exact H⟩
    · rintro ⟨w, hw, H⟩
      exact ⟨w, hw, by rw [h w hw]; exact H⟩
  | thr k S =>
    show k ≤ (S.filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => u' w = true)).card
    have e : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by
        show u w = true ↔ u' w = true
        rw [h w hw])
    rw [e]

/-- Relabel the wires of a gate along an embedding. -/
def Gate.map {W W' : Type} (f : W ↪ W') : Gate W → Gate W'
  | .neg w => .neg (f w)
  | .conj S => .conj (S.map f)
  | .disj S => .disj (S.map f)
  | .thr k S => .thr k (S.map f)

theorem Gate.wires_map {W W' : Type} (f : W ↪ W') (g : Gate W) :
    (g.map f).wires = g.wires.map f := by
  cases g <;> simp [Gate.map, Gate.wires]

theorem Gate.holds_map {W W' : Type} (f : W ↪ W') (g : Gate W) (u : W' → Bool) :
    (g.map f).holds u ↔ g.holds (fun w => u (f w)) := by
  cases g with
  | neg w => exact Iff.rfl
  | conj S =>
    show (∀ w ∈ S.map f, u w = true) ↔ ∀ w ∈ S, u (f w) = true
    constructor
    · intro H w hw
      exact H (f w) (Finset.mem_map_of_mem f hw)
    · intro H w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw
      exact H a ha
  | disj S =>
    show (∃ w ∈ S.map f, u w = true) ↔ ∃ w ∈ S, u (f w) = true
    constructor
    · rintro ⟨w, hw, H⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw
      exact ⟨a, ha, H⟩
    · rintro ⟨a, ha, H⟩
      exact ⟨f a, Finset.mem_map_of_mem f ha, H⟩
  | thr k S =>
    show k ≤ ((S.map f).filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => u (f w) = true)).card
    rw [Finset.filter_map, Finset.card_map]
    first
    | rfl
    | simp [Function.comp_def]

/-- Wires of a circuit, viewed inside a circuit with one extra gate. -/
def ThrCircuit.wireEmb (n s : ℕ) : (Fin n ⊕ Fin s) ↪ (Fin n ⊕ Fin (s + 1)) :=
  ⟨Sum.map id Fin.castSucc, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

theorem holds_map_wireEmb {n s : ℕ} (g : Gate (Fin n ⊕ Fin s)) (x : Fin n → Bool)
    (v' : Fin (s + 1) → Bool) :
    (g.map (ThrCircuit.wireEmb n s)).holds (Sum.elim x v') ↔
      g.holds (Sum.elim x (fun i => v' (Fin.castSucc i))) := by
  rw [Gate.holds_map]
  exact Gate.holds_congr _ _ _ (fun w _ => by
    cases w <;> first | rfl | simp [ThrCircuit.wireEmb])

open Classical in
/-- Fuel-bounded evaluation of a circuit. -/
def ThrCircuit.evalAux {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ℕ → Fin C.size → Bool
  | 0, _ => false
  | m + 1, i => decide ((C.gate i).holds (Sum.elim x (ThrCircuit.evalAux C x m)))

theorem ThrCircuit.evalAux_succ {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (m : ℕ)
    (i : Fin C.size) :
    C.evalAux x (m + 1) i = true ↔ (C.gate i).holds (Sum.elim x (C.evalAux x m)) := by
  first
  | exact decide_eq_true_iff
  | simp only [ThrCircuit.evalAux, decide_eq_true_eq]

theorem ThrCircuit.evalAux_stable {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (m : ℕ) :
    ∀ i : Fin C.size, C.level i < m → C.evalAux x m i = C.evalAux x (m + 1) i := by
  induction m with
  | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro i h
    have hw : ∀ w ∈ (C.gate i).wires,
        Sum.elim x (C.evalAux x m) w = Sum.elim x (C.evalAux x (m + 1)) w := by
      intro w hw
      cases w with
      | inl a => rfl
      | inr j =>
        have hl := C.level_lt i j hw
        exact ih j (by omega)
    exact bool_eq_of_iff ((C.evalAux_succ x m i).trans
      ((Gate.holds_congr _ _ _ hw).trans (C.evalAux_succ x (m + 1) i).symm))

theorem ThrCircuit.exists_cons {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∃ v : Fin C.size → Bool, ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i : Fin C.size, C.level i < N :=
    ⟨Finset.univ.sup (fun i => C.level i + 1), fun i =>
      Nat.lt_of_succ_le (Finset.le_sup (f := fun j => C.level j + 1) (Finset.mem_univ i))⟩
  have hfun : C.evalAux x N = C.evalAux x (N + 1) :=
    funext fun i => C.evalAux_stable x N i (hN i)
  refine ⟨C.evalAux x (N + 1), fun i => ?_⟩
  rw [C.evalAux_succ x N i, hfun]

theorem ThrCircuit.cons_unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v v' : Fin C.size → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v))
    (hv' : ∀ i, v' i = true ↔ (C.gate i).holds (Sum.elim x v')) : v = v' := by
  have key : ∀ m, ∀ i, C.level i < m → v i = v' i := by
    intro m
    induction m with
    | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro i h
      have hw : ∀ w ∈ (C.gate i).wires, Sum.elim x v w = Sum.elim x v' w := by
        intro w hw
        cases w with
        | inl a => rfl
        | inr j =>
          have hl := C.level_lt i j hw
          exact ih j (by omega)
      exact bool_eq_of_iff ((hv i).trans ((Gate.holds_congr _ _ _ hw).trans (hv' i).symm))
  funext i
  exact key _ i (Nat.lt_succ_self _)

def ThrCircuit.complGate {n : ℕ} (C : ThrCircuit n) (i : Fin (C.size + 1)) :
    Gate (Fin n ⊕ Fin (C.size + 1)) :=
  Fin.lastCases (motive := fun _ => Gate (Fin n ⊕ Fin (C.size + 1)))
    (Gate.neg (Sum.inr (Fin.castSucc C.out)))
    (fun j => (C.gate j).map (ThrCircuit.wireEmb n C.size)) i

def ThrCircuit.complLevel {n : ℕ} (C : ThrCircuit n) (i : Fin (C.size + 1)) : ℕ :=
  Fin.lastCases (motive := fun _ => ℕ) (C.level C.out + 1) (fun j => C.level j) i

theorem ThrCircuit.complGate_last {n : ℕ} (C : ThrCircuit n) :
    C.complGate (Fin.last C.size) = Gate.neg (Sum.inr (Fin.castSucc C.out)) := by
  simp [ThrCircuit.complGate]

theorem ThrCircuit.complGate_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    C.complGate (Fin.castSucc j) = (C.gate j).map (ThrCircuit.wireEmb n C.size) := by
  simp [ThrCircuit.complGate]

theorem ThrCircuit.complLevel_last {n : ℕ} (C : ThrCircuit n) :
    C.complLevel (Fin.last C.size) = C.level C.out + 1 := by
  simp [ThrCircuit.complLevel]

theorem ThrCircuit.complLevel_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    C.complLevel (Fin.castSucc j) = C.level j := by
  simp [ThrCircuit.complLevel]

theorem ThrCircuit.complLevel_lt {n : ℕ} (C : ThrCircuit n) (i j : Fin (C.size + 1))
    (hj : Sum.inr j ∈ (C.complGate i).wires) : C.complLevel j < C.complLevel i := by
  induction i using Fin.lastCases with
  | last =>
    rw [C.complGate_last] at hj
    have hjeq : j = Fin.castSucc C.out := by simpa [Gate.wires] using hj
    subst hjeq
    rw [C.complLevel_last, C.complLevel_castSucc]
    omega
  | cast i =>
    rw [C.complGate_castSucc, Gate.wires_map, Finset.mem_map] at hj
    obtain ⟨w, hw, hwj⟩ := hj
    cases w with
    | inl a =>
      have hwj' : (Sum.inl a : Fin n ⊕ Fin (C.size + 1)) = Sum.inr j := hwj
      exact absurd hwj' Sum.inl_ne_inr
    | inr j' =>
      have hwj' : (Sum.inr (Fin.castSucc j') : Fin n ⊕ Fin (C.size + 1)) = Sum.inr j := hwj
      have h3 : Fin.castSucc j' = j := Sum.inr.inj hwj'
      subst h3
      rw [C.complLevel_castSucc, C.complLevel_castSucc]
      exact C.level_lt i j' hw

/-- The circuit with one negation gate added on top of the output. -/
def ThrCircuit.negOut {n : ℕ} (C : ThrCircuit n) : ThrCircuit n where
  size := C.size + 1
  gate := C.complGate
  out := Fin.last C.size
  level := C.complLevel
  level_lt := C.complLevel_lt

theorem ThrCircuit.negOut_gate_last {n : ℕ} (C : ThrCircuit n) :
    C.negOut.gate (Fin.last C.size) = Gate.neg (Sum.inr (Fin.castSucc C.out)) :=
  C.complGate_last

theorem ThrCircuit.negOut_gate_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    C.negOut.gate (Fin.castSucc j) = (C.gate j).map (ThrCircuit.wireEmb n C.size) :=
  C.complGate_castSucc j

theorem ThrCircuit.negOut_holds_castSucc {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin C.negOut.size → Bool) (i : Fin C.size) :
    (C.negOut.gate (Fin.castSucc i)).holds (Sum.elim x v') ↔
      (C.gate i).holds (Sum.elim x (fun j => v' (Fin.castSucc j))) := by
  rw [C.negOut_gate_castSucc]
  exact holds_map_wireEmb (C.gate i) x v'

def extendVal {s : ℕ} (v : Fin s → Bool) (b : Bool) (i : Fin (s + 1)) : Bool :=
  Fin.lastCases (motive := fun _ => Bool) b v i

theorem extendVal_last {s : ℕ} (v : Fin s → Bool) (b : Bool) :
    extendVal v b (Fin.last s) = b := by
  simp [extendVal]

theorem extendVal_castSucc {s : ℕ} (v : Fin s → Bool) (b : Bool) (j : Fin s) :
    extendVal v b (Fin.castSucc j) = v j := by
  simp [extendVal]

theorem ThrCircuit.negOut_accepts {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    C.negOut.Accepts x ↔ ¬ C.Accepts x := by
  constructor
  · rintro ⟨v', hv', hout⟩ ⟨v, hv, hvout⟩
    have hres : ∀ i, v' (Fin.castSucc i) = true ↔
        (C.gate i).holds (Sum.elim x (fun j => v' (Fin.castSucc j))) :=
      fun i => (hv' (Fin.castSucc i)).trans (C.negOut_holds_castSucc x v' i)
    have heq := C.cons_unique x (fun j => v' (Fin.castSucc j)) v hres hv
    have hl := hv' (Fin.last C.size)
    rw [C.negOut_gate_last] at hl
    have h1 : v' (Fin.castSucc C.out) = false := hl.1 hout
    have h2 : v' (Fin.castSucc C.out) = v C.out := congrFun heq C.out
    rw [h2, hvout] at h1
    cases h1
  · intro hna
    obtain ⟨v, hv⟩ := C.exists_cons x
    refine ⟨extendVal v (!(v C.out)), ?_, ?_⟩
    · show ∀ i : Fin (C.size + 1), extendVal v (!(v C.out)) i = true ↔
          (C.negOut.gate i).holds (Sum.elim x (extendVal v (!(v C.out))))
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [C.negOut_gate_last]
        show extendVal v (!(v C.out)) (Fin.last C.size) = true ↔
          extendVal v (!(v C.out)) (Fin.castSucc C.out) = false
        rw [extendVal_last, extendVal_castSucc]
        cases h : v C.out <;> simp
      | cast j =>
        refine Iff.trans ?_ (C.negOut_holds_castSucc x (extendVal v (!(v C.out))) j).symm
        simp only [extendVal_castSucc]
        exact hv j
    · show extendVal v (!(v C.out)) (Fin.last C.size) = true
      rw [extendVal_last]
      cases h : v C.out with
      | false => rfl
      | true => exact (hna ⟨v, hv, h⟩).elim

theorem pow_le_pow_add_two (n c : ℕ) : n ^ c ≤ n ^ (c + 2) + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have h1 : 0 ^ c ≤ 1 ^ c := Nat.pow_le_pow_left (Nat.zero_le 1) c
    rw [Nat.one_pow] at h1
    exact le_trans h1 (Nat.le_add_left 1 _)
  · have h2 : n ^ c ≤ n ^ (c + 2) := Nat.pow_le_pow_right h (by omega)
    exact Nat.le_succ_of_le h2

theorem tc0_compl {L L' : Set (List Bool)} (hL : InTC0 L) (h : ∀ x, x ∈ L' ↔ x ∉ L) :
    InTC0 L' := by
  obtain ⟨d, c, hC⟩ := hL
  refine ⟨d + 1, c + 2, fun n => ?_⟩
  obtain ⟨C, hsize, hlev, hacc⟩ := hC n
  refine ⟨C.negOut, ?_, ?_, ?_⟩
  · show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    have := pow_le_pow_add_two n c
    omega
  · show ∀ i : Fin (C.size + 1), C.complLevel i < d + 1
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [C.complLevel_last]
      have := hlev C.out
      omega
    | cast j =>
      rw [C.complLevel_castSucc]
      have := hlev j
      omega
  · intro x
    exact (C.negOut_accepts x).trans ((not_congr (hacc x)).trans (h _).symm)

theorem main : Hypothesis → Result := by
  intro hyp M k A hbound
  have hNEXP : InNEXP {x | (M.withAcc Aᶜ).Accepts x} :=
    ⟨M.withAcc Aᶜ, k, fun x =>
      ⟨fun t c hr => hbound x t c ((NTM.reach_withAcc M Aᶜ t _ c).1 hr), Iff.rfl⟩⟩
  apply tc0_compl (hyp _ hNEXP)
  intro x
  show M.AllHaltIn A x ↔ ¬ (M.withAcc Aᶜ).Accepts x
  constructor
  · rintro h ⟨t, c, hr, hh, hc⟩
    exact (show c.1 ∉ A from hc) (h t c ((NTM.reach_withAcc M Aᶜ t _ c).1 hr) hh)
  · intro h t c hr hh
    by_contra hc
    exact h ⟨t, c, (NTM.reach_withAcc M Aᶜ t _ c).2 hr, hh, hc⟩

theorem reverse : Result → Hypothesis := by
  intro hres L hL
  obtain ⟨M, k, hM⟩ := hL
  apply tc0_compl (hres M k M.acceptingᶜ (fun x t c hr => (hM x).1 t c hr))
  intro x
  rw [(hM x).2]
  show M.Accepts x ↔ ¬ M.AllHaltIn M.acceptingᶜ x
  constructor
  · rintro ⟨t, c, hr, hh, hc⟩ h
    exact (show c.1 ∉ M.accepting from h t c hr hh) hc
  · intro h
    by_contra hna
    exact h (fun t c hr hh => (show c.1 ∉ M.accepting from fun hc => hna ⟨t, c, hr, hh, hc⟩))
