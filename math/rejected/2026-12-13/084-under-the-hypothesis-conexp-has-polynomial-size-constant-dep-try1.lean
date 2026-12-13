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
/-- coNEXP is contained in non-uniform TC0: the complement of every NEXP language
has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP L → InTC0 Lᶜ

-- @@ Proof
def lift (n s : ℕ) : Fin n ⊕ Fin s ↪ Fin n ⊕ Fin (s + 1) where
  toFun := Sum.map id Fin.castSucc
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all [Fin.castSucc_inj]

theorem lift_inl (n s : ℕ) (a : Fin n) : lift n s (Sum.inl a) = Sum.inl a := rfl

theorem lift_inr (n s : ℕ) (j : Fin s) :
    lift n s (Sum.inr j) = Sum.inr (Fin.castSucc j) := rfl

def Gate.map {W V : Type} (f : W ↪ V) : Gate W → Gate V
  | .neg w => .neg (f w)
  | .conj S => .conj (S.map f)
  | .disj S => .disj (S.map f)
  | .thr k S => .thr k (S.map f)

theorem Gate.wires_map {W V : Type} (f : W ↪ V) (g : Gate W) :
    (g.map f).wires = g.wires.map f := by
  cases g <;> simp [Gate.map, Gate.wires]

theorem Gate.holds_map {W V : Type} (f : W ↪ V) (u : V → Bool) (g : Gate W) :
    (g.map f).holds u ↔ g.holds (u ∘ f) := by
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
    · rintro ⟨w, hw, hu⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw
      exact ⟨a, ha, hu⟩
    · rintro ⟨a, ha, hu⟩
      exact ⟨f a, Finset.mem_map_of_mem f ha, hu⟩
  | thr k S =>
    show k ≤ ((S.map f).filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => u (f w) = true)).card
    first
      | (rw [Finset.filter_map, Finset.card_map]; done)
      | (rw [Finset.filter_map, Finset.card_map]; rfl)
      | (simp [Finset.filter_map, Function.comp_def]; done)

theorem Gate.holds_congr {W : Type} (g : Gate W) {u u' : W → Bool}
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    show u w = false ↔ u' w = false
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
    · rintro ⟨w, hw, hu⟩
      refine ⟨w, hw, ?_⟩
      rw [← h w hw]
      exact hu
    · rintro ⟨w, hw, hu⟩
      refine ⟨w, hw, ?_⟩
      rw [h w hw]
      exact hu
  | thr k S =>
    show k ≤ (S.filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => u' w = true)).card
    have e : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h w hw])
    rw [e]

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem ThrCircuit.consistent_unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v w : Fin C.size → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v))
    (hw : ∀ i, w i = true ↔ (C.gate i).holds (Sum.elim x w)) : v = w := by
  have key : ∀ m : ℕ, ∀ i, C.level i < m → v i = w i := by
    intro m
    induction m with
    | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have hagree : ∀ u ∈ (C.gate i).wires, Sum.elim x v u = Sum.elim x w u := by
        intro u hu
        cases u with
        | inl a => rfl
        | inr j =>
          have hj := C.level_lt i j hu
          exact ih j (by omega)
      exact bool_eq_of_iff ((hv i).trans ((Gate.holds_congr _ hagree).trans (hw i).symm))
  funext i
  exact key (C.level i + 1) i (Nat.lt_succ_self _)

theorem ThrCircuit.exists_consistent {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∃ v : Fin C.size → Bool, ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  classical
  have key : ∀ m : ℕ, ∃ v : Fin C.size → Bool, ∀ i, C.level i < m →
      (v i = true ↔ (C.gate i).holds (Sum.elim x v)) := by
    intro m
    induction m with
    | zero => exact ⟨fun _ => false, fun i h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih
      let v' : Fin C.size → Bool := fun i =>
        if C.level i < m then v i else decide ((C.gate i).holds (Sum.elim x v))
      have hagree : ∀ i, C.level i ≤ m → ∀ u ∈ (C.gate i).wires,
          Sum.elim x v' u = Sum.elim x v u := by
        intro i hi u hu
        cases u with
        | inl a => rfl
        | inr j =>
          have hj := C.level_lt i j hu
          have hjm : C.level j < m := by omega
          show v' j = v j
          simp only [v', if_pos hjm]
      refine ⟨v', fun i hi => ?_⟩
      have hc : (C.gate i).holds (Sum.elim x v') ↔ (C.gate i).holds (Sum.elim x v) :=
        Gate.holds_congr _ (hagree i (by omega))
      rw [hc]
      by_cases hlt : C.level i < m
      · have e : v' i = v i := by simp only [v', if_pos hlt]
        rw [e]
        exact hv i hlt
      · have e : v' i = decide ((C.gate i).holds (Sum.elim x v)) := by
          simp only [v', if_neg hlt]
        rw [e]
        first
          | exact decide_eq_true_iff
          | simp
  obtain ⟨v, hv⟩ := key (Finset.univ.sup C.level + 1)
  exact ⟨v, fun i => hv i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩

def complGate {n : ℕ} (C : ThrCircuit n) (i : Fin (C.size + 1)) :
    Gate (Fin n ⊕ Fin (C.size + 1)) :=
  Fin.lastCases (motive := fun _ => Gate (Fin n ⊕ Fin (C.size + 1)))
    (Gate.neg (Sum.inr (Fin.castSucc C.out)))
    (fun j => (C.gate j).map (lift n C.size)) i

def complLevel {n : ℕ} (C : ThrCircuit n) (d : ℕ) (i : Fin (C.size + 1)) : ℕ :=
  Fin.lastCases (motive := fun _ => ℕ) d (fun j => C.level j) i

theorem complGate_last {n : ℕ} (C : ThrCircuit n) :
    complGate C (Fin.last C.size) = Gate.neg (Sum.inr (Fin.castSucc C.out)) := by
  simp only [complGate, Fin.lastCases_last]

theorem complGate_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    complGate C (Fin.castSucc j) = (C.gate j).map (lift n C.size) := by
  simp only [complGate, Fin.lastCases_castSucc]

theorem complLevel_last {n : ℕ} (C : ThrCircuit n) (d : ℕ) :
    complLevel C d (Fin.last C.size) = d := by
  simp only [complLevel, Fin.lastCases_last]

theorem complLevel_castSucc {n : ℕ} (C : ThrCircuit n) (d : ℕ) (j : Fin C.size) :
    complLevel C d (Fin.castSucc j) = C.level j := by
  simp only [complLevel, Fin.lastCases_castSucc]

theorem compl_level_lt {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d) :
    ∀ i j : Fin (C.size + 1), Sum.inr j ∈ (complGate C i).wires →
      complLevel C d j < complLevel C d i := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    intro j hij
    rw [complGate_last] at hij
    simp only [Gate.wires, Finset.mem_singleton, Sum.inr.injEq] at hij
    subst hij
    rw [complLevel_last, complLevel_castSucc]
    exact hd _
  | cast i =>
    intro j hij
    rw [complGate_castSucc, Gate.wires_map, Finset.mem_map] at hij
    obtain ⟨w, hw, hwj⟩ := hij
    cases w with
    | inl a =>
      rw [lift_inl] at hwj
      cases hwj
    | inr k =>
      rw [lift_inr, Sum.inr.injEq] at hwj
      subst hwj
      rw [complLevel_castSucc, complLevel_castSucc]
      exact C.level_lt i k hw

theorem complLevel_lt {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d) :
    ∀ i : Fin (C.size + 1), complLevel C d i < d + 1 := by
  intro i
  induction i using Fin.lastCases with
  | last => rw [complLevel_last]; omega
  | cast j =>
    rw [complLevel_castSucc]
    have := hd j
    omega

def complCircuit {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d) :
    ThrCircuit n where
  size := C.size + 1
  gate := complGate C
  out := Fin.last C.size
  level := complLevel C d
  level_lt := compl_level_lt C d hd

theorem complCircuit_accepts {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d)
    (x : Fin n → Bool) : (complCircuit C d hd).Accepts x ↔ ¬ C.Accepts x := by
  obtain ⟨v, hv⟩ := C.exists_consistent x
  have hacc : C.Accepts x ↔ v C.out = true := by
    constructor
    · rintro ⟨u, hu, hout⟩
      rw [C.consistent_unique x v u hv hu]
      exact hout
    · intro h
      exact ⟨v, hv, h⟩
  let v' : Fin (C.size + 1) → Bool := fun i =>
    Fin.lastCases (motive := fun _ => Bool) (!v C.out) (fun j => v j) i
  have hv'cs : ∀ j : Fin C.size, v' (Fin.castSucc j) = v j := by
    intro j
    simp only [v', Fin.lastCases_castSucc]
  have hv'last : v' (Fin.last C.size) = !v C.out := by
    simp only [v', Fin.lastCases_last]
  have hcomp : (Sum.elim x v') ∘ (lift n C.size) = Sum.elim x v := by
    funext u
    cases u with
    | inl a => rfl
    | inr j => exact hv'cs j
  have hv' : ∀ i : Fin (C.size + 1),
      v' i = true ↔ (complGate C i).holds (Sum.elim x v') := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [complGate_last, hv'last]
      show (!v C.out) = true ↔ v' (Fin.castSucc C.out) = false
      rw [hv'cs]
      cases v C.out <;> simp
    | cast j =>
      rw [complGate_castSucc, Gate.holds_map, hcomp, hv'cs]
      exact hv j
  have hC' : (complCircuit C d hd).Accepts x ↔ v' (Fin.last C.size) = true := by
    constructor
    · rintro ⟨u, hu, hout⟩
      exact (congrFun ((complCircuit C d hd).consistent_unique x v' u hv' hu)
        (Fin.last C.size)).trans hout
    · intro h
      exact ⟨v', hv', h⟩
  rw [hC', hacc, hv'last]
  cases v C.out <;> simp

theorem tc0_compl {L : Set (List Bool)} (h : InTC0 L) : InTC0 Lᶜ := by
  obtain ⟨d, c, hC⟩ := h
  refine ⟨d + 1, c + 2, fun n => ?_⟩
  obtain ⟨C, hsize, hlev, hacc⟩ := hC n
  refine ⟨complCircuit C d hlev, ?_, complLevel_lt C d hlev, fun x => ?_⟩
  · show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    have hp : n ^ c ≤ n ^ (c + 2) + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · cases c with
        | zero => first | (simp; done) | decide
        | succ k => first | (simp; done) | (rw [Nat.zero_pow (Nat.succ_pos k)]; omega)
      · exact le_trans (Nat.pow_le_pow_right hn (by omega)) (Nat.le_succ _)
    omega
  · rw [complCircuit_accepts, hacc, Set.mem_compl_iff]

theorem main : Hypothesis → Result := fun h L hL => tc0_compl (h L hL)

theorem reverse : Result → Hypothesis := by
  intro h L hL
  have := tc0_compl (h L hL)
  rwa [compl_compl] at this
