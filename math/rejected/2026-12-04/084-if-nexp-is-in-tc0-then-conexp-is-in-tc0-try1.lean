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
/-- coNEXP is contained in non-uniform TC0: complements of NEXP languages have
polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP L → InTC0 Lᶜ

-- @@ Proof
def Gate.emb {W V : Type} (f : W ↪ V) : Gate W → Gate V
  | .neg w => .neg (f w)
  | .conj S => .conj (S.map f)
  | .disj S => .disj (S.map f)
  | .thr k S => .thr k (S.map f)

theorem Gate.wires_emb {W V : Type} (f : W ↪ V) (g : Gate W) :
    (g.emb f).wires = g.wires.map f := by
  cases g <;> simp [Gate.emb, Gate.wires]

theorem Gate.holds_emb {W V : Type} (f : W ↪ V) (u : V → Bool) (g : Gate W) :
    (g.emb f).holds u ↔ g.holds (u ∘ f) := by
  cases g with
  | neg w => exact Iff.rfl
  | conj S =>
    show (∀ w ∈ S.map f, u w = true) ↔ (∀ w ∈ S, u (f w) = true)
    constructor
    · intro H w hw
      exact H (f w) (Finset.mem_map_of_mem f hw)
    · intro H w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      exact H a ha
  | disj S =>
    show (∃ w ∈ S.map f, u w = true) ↔ (∃ w ∈ S, u (f w) = true)
    constructor
    · rintro ⟨w, hw, hu⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      exact ⟨a, ha, hu⟩
    · rintro ⟨a, ha, hu⟩
      exact ⟨f a, Finset.mem_map_of_mem f ha, hu⟩
  | thr k S =>
    show k ≤ ((S.map f).filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => u (f w) = true)).card
    (rw [Finset.filter_map, Finset.card_map]) <;> first | rfl | simp [Function.comp_def]

theorem Gate.holds_congr {W : Type} (g : Gate W) (u u' : W → Bool)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    show u w = false ↔ u' w = false
    rw [h w (Finset.mem_singleton_self w)]
  | conj S =>
    show (∀ w ∈ S, u w = true) ↔ (∀ w ∈ S, u' w = true)
    exact forall_congr' fun w => imp_congr_right fun hw => by rw [h w hw]
  | disj S =>
    show (∃ w ∈ S, u w = true) ↔ (∃ w ∈ S, u' w = true)
    exact exists_congr fun w => and_congr_right fun hw => by rw [h w hw]
  | thr k S =>
    show k ≤ (S.filter (fun w => u w = true)).card ↔ k ≤ (S.filter (fun w => u' w = true)).card
    have e : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h w hw])
    rw [e]

open Classical in
def ThrCircuit.stepV {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) : Fin C.size → Bool :=
  fun i => decide ((C.gate i).holds (Sum.elim x v))

theorem ThrCircuit.stepV_true {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) (i : Fin C.size) :
    C.stepV x v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  simp [ThrCircuit.stepV]

theorem ThrCircuit.iter_stable {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v0 : Fin C.size → Bool) :
    ∀ t : ℕ, ∀ i, C.level i < t → ∀ s : ℕ,
      (C.stepV x)^[t + s] v0 i = (C.stepV x)^[t] v0 i := by
  intro t
  induction t with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ t ih =>
    intro i hi s
    have e : t + 1 + s = (t + s) + 1 := by omega
    rw [e, Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply Bool.eq_iff_iff.mpr
    rw [C.stepV_true, C.stepV_true]
    apply Gate.holds_congr
    intro w hw
    rcases w with w | w
    · rfl
    · have := C.level_lt i w hw
      exact ih w (by omega) s

theorem ThrCircuit.exists_consistent {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (T : ℕ) (hT : ∀ i, C.level i < T) :
    ∃ v : Fin C.size → Bool, ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  refine ⟨(C.stepV x)^[T] (fun _ => false), fun i => ?_⟩
  have h := C.iter_stable x (fun _ => false) T i (hT i) 1
  rw [← h, Function.iterate_succ_apply', C.stepV_true]

theorem ThrCircuit.consistent_unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v w : Fin C.size → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v))
    (hw : ∀ i, w i = true ↔ (C.gate i).holds (Sum.elim x w)) : v = w := by
  have key : ∀ t : ℕ, ∀ i, C.level i < t → v i = w i := by
    intro t
    induction t with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ t ih =>
      intro i hi
      rw [Bool.eq_iff_iff, hv i, hw i]
      apply Gate.holds_congr
      intro u hu
      rcases u with u | u
      · rfl
      · have := C.level_lt i u hu
        exact ih u (by omega)
  funext i
  exact key _ i (Nat.lt_succ_self _)

def liftW (n m : ℕ) : (Fin n ⊕ Fin m) ↪ (Fin n ⊕ Fin (m + 1)) :=
  ⟨Sum.map id Fin.castSucc, by
    intro a b h
    rcases a with a | a <;> rcases b with b | b <;> simp_all⟩

theorem liftW_apply (n m : ℕ) (w : Fin n ⊕ Fin m) :
    liftW n m w = Sum.map id Fin.castSucc w := rfl

theorem elim_comp_liftW {n m : ℕ} (x : Fin n → Bool) (v' : Fin (m + 1) → Bool) :
    (Sum.elim x v') ∘ (liftW n m) = Sum.elim x (fun j => v' (Fin.castSucc j)) := by
  funext w
  rcases w with w | w <;> first | rfl | simp [liftW_apply]

def negGate {n : ℕ} (C : ThrCircuit n) (i : Fin (C.size + 1)) :
    Gate (Fin n ⊕ Fin (C.size + 1)) :=
  Fin.lastCases (motive := fun _ => Gate (Fin n ⊕ Fin (C.size + 1)))
    (Gate.neg (Sum.inr (Fin.castSucc C.out)))
    (fun j => (C.gate j).emb (liftW n C.size)) i

theorem negGate_last {n : ℕ} (C : ThrCircuit n) :
    negGate C (Fin.last C.size) = Gate.neg (Sum.inr (Fin.castSucc C.out)) := by
  simp [negGate]

theorem negGate_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    negGate C (Fin.castSucc j) = (C.gate j).emb (liftW n C.size) := by
  simp [negGate]

def negLevel {n : ℕ} (C : ThrCircuit n) (i : Fin (C.size + 1)) : ℕ :=
  Fin.lastCases (motive := fun _ => ℕ) (C.level C.out + 1) C.level i

theorem negLevel_last {n : ℕ} (C : ThrCircuit n) :
    negLevel C (Fin.last C.size) = C.level C.out + 1 := by
  simp [negLevel]

theorem negLevel_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    negLevel C (Fin.castSucc j) = C.level j := by
  simp [negLevel]

theorem negLevel_lt {n : ℕ} (C : ThrCircuit n) :
    ∀ i j : Fin (C.size + 1), Sum.inr j ∈ (negGate C i).wires →
      negLevel C j < negLevel C i := by
  intro i j hj
  induction i using Fin.lastCases with
  | last =>
    rw [negGate_last] at hj
    simp only [Gate.wires, Finset.mem_singleton, Sum.inr.injEq] at hj
    subst hj
    rw [negLevel_castSucc, negLevel_last]
    omega
  | cast i =>
    rw [negGate_castSucc, Gate.wires_emb, Finset.mem_map] at hj
    obtain ⟨w, hw, hwj⟩ := hj
    rcases w with w | w
    · rw [liftW_apply] at hwj
      simp at hwj
    · rw [liftW_apply] at hwj
      simp only [Sum.map_inr, Sum.inr.injEq] at hwj
      subst hwj
      rw [negLevel_castSucc, negLevel_castSucc]
      exact C.level_lt i w hw

def negCirc {n : ℕ} (C : ThrCircuit n) : ThrCircuit n where
  size := C.size + 1
  gate := negGate C
  out := Fin.last C.size
  level := negLevel C
  level_lt := negLevel_lt C

theorem negLevel_bound {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hlev : ∀ i, C.level i < d) :
    ∀ i : Fin (C.size + 1), negLevel C i < d + 1 := by
  intro i
  induction i using Fin.lastCases with
  | last => rw [negLevel_last]; have := hlev C.out; omega
  | cast i => rw [negLevel_castSucc]; have := hlev i; omega

theorem negCirc_holds_castSucc {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin (C.size + 1) → Bool) (i : Fin C.size) :
    ((negCirc C).gate (Fin.castSucc i)).holds (Sum.elim x v') ↔
      (C.gate i).holds (Sum.elim x (fun j => v' (Fin.castSucc j))) := by
  show (negGate C (Fin.castSucc i)).holds (Sum.elim x v') ↔ _
  rw [negGate_castSucc, Gate.holds_emb, elim_comp_liftW]

theorem negCirc_holds_last {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin (C.size + 1) → Bool) :
    ((negCirc C).gate (Fin.last C.size)).holds (Sum.elim x v') ↔
      v' (Fin.castSucc C.out) = false := by
  show (negGate C (Fin.last C.size)).holds (Sum.elim x v') ↔ _
  rw [negGate_last] <;> rfl

theorem negCirc_consistent {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)) (hvout : v C.out = false) :
    ∀ i : Fin (C.size + 1), Fin.lastCases (motive := fun _ => Bool) true v i = true ↔
      ((negCirc C).gate i).holds
        (Sum.elim x (fun j => Fin.lastCases (motive := fun _ => Bool) true v j)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [negCirc_holds_last]
    simp [hvout]
  | cast i =>
    rw [negCirc_holds_castSucc]
    simp only [Fin.lastCases_castSucc]
    exact hv i

theorem negCirc_accepts {n : ℕ} (C : ThrCircuit n) (T : ℕ) (hT : ∀ i, C.level i < T)
    (x : Fin n → Bool) : (negCirc C).Accepts x ↔ ¬ C.Accepts x := by
  constructor
  · rintro ⟨v', hv', hout⟩ ⟨w, hw, hwout⟩
    have hc : ∀ i : Fin C.size, v' (Fin.castSucc i) = true ↔
        (C.gate i).holds (Sum.elim x (fun j => v' (Fin.castSucc j))) :=
      fun i => (hv' (Fin.castSucc i)).trans (negCirc_holds_castSucc C x v' i)
    have heq := C.consistent_unique x (fun j => v' (Fin.castSucc j)) w hc hw
    have hlast : v' (Fin.castSucc C.out) = false :=
      (negCirc_holds_last C x v').mp ((hv' (Fin.last C.size)).mp hout)
    have hw0 : w C.out = false := (congrFun heq C.out).symm.trans hlast
    rw [hw0] at hwout
    cases hwout
  · intro hn
    obtain ⟨v, hv⟩ := C.exists_consistent x T hT
    have hvout : v C.out = false := by
      cases h : v C.out
      · rfl
      · exact (hn ⟨v, hv, h⟩).elim
    refine ⟨(fun j : Fin (C.size + 1) => Fin.lastCases (motive := fun _ => Bool) true v j),
      negCirc_consistent C x v hv hvout, ?_⟩
    show Fin.lastCases (motive := fun _ => Bool) true v (Fin.last C.size) = true
    simp

theorem powBound (n a b : ℕ) (hab : a ≤ b) : n ^ a ≤ n ^ b + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [pow_zero]
      exact Nat.le_add_left 1 _
    · rw [zero_pow (by omega : a ≠ 0)]
      exact Nat.zero_le _
  · exact le_trans (Nat.pow_le_pow_right h hab) (Nat.le_succ _)

theorem main : Hypothesis → Result := by
  intro H L hL
  obtain ⟨d, c, hC⟩ := H L hL
  refine ⟨d + 1, c + 2, fun n => ?_⟩
  obtain ⟨C, hsize, hlev, hacc⟩ := hC n
  refine ⟨negCirc C, ?_, ?_, ?_⟩
  · show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    have h1 := powBound n c (c + 2) (by omega)
    omega
  · exact negLevel_bound C d hlev
  · intro x
    rw [negCirc_accepts C d hlev x, hacc x]
    first | exact Iff.rfl | simp
