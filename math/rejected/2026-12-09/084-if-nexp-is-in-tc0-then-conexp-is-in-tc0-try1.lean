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
/-- Every coNEXP language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP Lᶜ → InTC0 L

-- @@ Proof
theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  revert h; cases a <;> cases b <;> decide

theorem Gate.holds_congr {W : Type} (g : Gate W) (u u' : W → Bool)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    simp only [Gate.holds]
    simp [Gate.wires] at h
    rw [h]
  | conj S =>
    simp only [Gate.holds]
    simp only [Gate.wires] at h
    constructor
    · intro H w hw; rw [← h w hw]; exact H w hw
    · intro H w hw; rw [h w hw]; exact H w hw
  | disj S =>
    simp only [Gate.holds]
    simp only [Gate.wires] at h
    constructor
    · rintro ⟨w, hw, hw'⟩; exact ⟨w, hw, by rw [← h w hw]; exact hw'⟩
    · rintro ⟨w, hw, hw'⟩; exact ⟨w, hw, by rw [h w hw]; exact hw'⟩
  | thr k S =>
    simp only [Gate.holds]
    simp only [Gate.wires] at h
    have hS : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h w hw])
    rw [hS]

def Gate.map {W W' : Type} (e : W ↪ W') : Gate W → Gate W'
  | .neg w => .neg (e w)
  | .conj S => .conj (S.map e)
  | .disj S => .disj (S.map e)
  | .thr k S => .thr k (S.map e)

theorem Gate.wires_map {W W' : Type} (e : W ↪ W') (g : Gate W) :
    (g.map e).wires = g.wires.map e := by
  cases g <;> simp [Gate.map, Gate.wires, Finset.map_singleton]

theorem Gate.holds_map {W W' : Type} (e : W ↪ W') (g : Gate W) (u : W' → Bool) :
    (g.map e).holds u ↔ g.holds (u ∘ e) := by
  cases g with
  | neg w => simp [Gate.map, Gate.holds]
  | conj S => simp [Gate.map, Gate.holds]
  | disj S => simp [Gate.map, Gate.holds]
  | thr k S =>
    simp only [Gate.map, Gate.holds]
    (rw [Finset.filter_map, Finset.card_map]) <;> rfl

theorem ThrCircuit.agree {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v w : Fin C.size → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v))
    (hw : ∀ i, w i = true ↔ (C.gate i).holds (Sum.elim x w)) :
    ∀ m i, C.level i < m → v i = w i := by
  intro m
  induction m with
  | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    apply bool_eq_of_iff
    rw [hv i, hw i]
    apply Gate.holds_congr
    intro u hu
    cases u with
    | inl a => rfl
    | inr j => exact ih j (by have := C.level_lt i j hu; omega)

def stepVal {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (v : Fin C.size → Bool) :
    Fin C.size → Bool :=
  fun i => @decide ((C.gate i).holds (Sum.elim x v))
    (Classical.propDecidable ((C.gate i).holds (Sum.elim x v)))

theorem stepVal_true {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) (i : Fin C.size) :
    stepVal C x v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  unfold stepVal
  classical
  exact decide_eq_true_iff

theorem stepVal_stab {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∀ m i, C.level i < m →
      (stepVal C x)^[m] (fun _ : Fin C.size => false) i
        = (stepVal C x)^[m + 1] (fun _ : Fin C.size => false) i := by
  intro m
  induction m with
  | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    rw [Function.iterate_succ_apply' (f := stepVal C x) (n := m),
      Function.iterate_succ_apply' (f := stepVal C x) (n := m + 1)]
    apply bool_eq_of_iff
    rw [stepVal_true, stepVal_true]
    apply Gate.holds_congr
    intro u hu
    cases u with
    | inl a => rfl
    | inr j => exact ih j (by have := C.level_lt i j hu; omega)

theorem ThrCircuit.exists_val {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (d : ℕ)
    (hd : ∀ i, C.level i < d) :
    ∃ v : Fin C.size → Bool, ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  refine ⟨(stepVal C x)^[d] (fun _ : Fin C.size => false), fun i => ?_⟩
  have h1 := stepVal_stab C x d i (hd i)
  rw [h1, Function.iterate_succ_apply' (f := stepVal C x) (n := d), stepVal_true]

def embL (n s : ℕ) : Fin n ⊕ Fin s ↪ Fin n ⊕ Fin (s + 1) :=
  Function.Embedding.sumMap (Function.Embedding.refl _) Fin.castSuccEmb

theorem embL_inl {n s : ℕ} (a : Fin n) : embL n s (Sum.inl a) = Sum.inl a := by
  rfl

theorem embL_inr {n s : ℕ} (b : Fin s) : embL n s (Sum.inr b) = Sum.inr b.castSucc := by
  rfl

theorem elim_comp_embL {n s : ℕ} (x : Fin n → Bool) (v : Fin (s + 1) → Bool) :
    Sum.elim x v ∘ embL n s = Sum.elim x (v ∘ Fin.castSucc) := by
  funext w
  cases w with
  | inl a => simp only [Function.comp_apply, embL_inl, Sum.elim_inl]
  | inr b => simp only [Function.comp_apply, embL_inr, Sum.elim_inr]

def complGate {n : ℕ} (C : ThrCircuit n) :
    Fin (C.size + 1) → Gate (Fin n ⊕ Fin (C.size + 1)) :=
  fun i => Fin.lastCases (motive := fun _ => Gate (Fin n ⊕ Fin (C.size + 1)))
    (Gate.neg (Sum.inr (Fin.castSucc C.out))) (fun j => (C.gate j).map (embL n C.size)) i

theorem complGate_last {n : ℕ} (C : ThrCircuit n) :
    complGate C (Fin.last C.size) = Gate.neg (Sum.inr (Fin.castSucc C.out)) := by
  simp [complGate]

theorem complGate_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    complGate C j.castSucc = (C.gate j).map (embL n C.size) := by
  simp [complGate]

def complLevel {n : ℕ} (C : ThrCircuit n) : Fin (C.size + 1) → ℕ :=
  fun i => Fin.lastCases (motive := fun _ => ℕ) (C.level C.out + 1) C.level i

theorem complLevel_last {n : ℕ} (C : ThrCircuit n) :
    complLevel C (Fin.last C.size) = C.level C.out + 1 := by
  simp [complLevel]

theorem complLevel_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    complLevel C j.castSucc = C.level j := by
  simp [complLevel]

theorem complLevel_lt {n : ℕ} (C : ThrCircuit n) :
    ∀ i j : Fin (C.size + 1), Sum.inr j ∈ (complGate C i).wires →
      complLevel C j < complLevel C i := by
  intro i j hj
  induction i using Fin.lastCases with
  | last =>
    rw [complGate_last] at hj
    simp only [Gate.wires, Finset.mem_singleton] at hj
    have e1 := complLevel_last C
    have e2 := complLevel_castSucc C C.out
    rw [Sum.inr_injective hj]
    omega
  | cast i =>
    rw [complGate_castSucc, Gate.wires_map, Finset.mem_map] at hj
    obtain ⟨w, hw, hwe⟩ := hj
    cases w with
    | inl a =>
      rw [embL_inl] at hwe
      exact absurd hwe Sum.inl_ne_inr
    | inr b =>
      rw [embL_inr] at hwe
      rw [← Sum.inr_injective hwe]
      have e1 := complLevel_castSucc C b
      have e2 := complLevel_castSucc C i
      have := C.level_lt i b hw
      omega

theorem complLevel_bound {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d) :
    ∀ i : Fin (C.size + 1), complLevel C i < d + 1 := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    have e := complLevel_last C
    have := hd C.out
    omega
  | cast j =>
    have e := complLevel_castSucc C j
    have := hd j
    omega

def ThrCircuit.compl {n : ℕ} (C : ThrCircuit n) : ThrCircuit n where
  size := C.size + 1
  gate := complGate C
  out := Fin.last C.size
  level := complLevel C
  level_lt := complLevel_lt C

def extTrue {s : ℕ} (v : Fin s → Bool) : Fin (s + 1) → Bool :=
  fun i => Fin.lastCases (motive := fun _ => Bool) true v i

theorem extTrue_last {s : ℕ} (v : Fin s → Bool) : extTrue v (Fin.last s) = true := by
  simp [extTrue]

theorem extTrue_castSucc {s : ℕ} (v : Fin s → Bool) (j : Fin s) :
    extTrue v j.castSucc = v j := by
  simp [extTrue]

theorem extTrue_comp {s : ℕ} (v : Fin s → Bool) : extTrue v ∘ Fin.castSucc = v :=
  funext fun j => extTrue_castSucc v j

theorem compl_accepts {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d)
    (x : Fin n → Bool) : C.compl.Accepts x ↔ ¬ C.Accepts x := by
  show (∃ v : Fin (C.size + 1) → Bool,
      (∀ i, v i = true ↔ (complGate C i).holds (Sum.elim x v)) ∧
        v (Fin.last C.size) = true) ↔ ¬ C.Accepts x
  constructor
  · rintro ⟨v', hv', hout⟩ ⟨w, hw, hwout⟩
    have hv : ∀ i, (v' ∘ Fin.castSucc) i = true ↔
        (C.gate i).holds (Sum.elim x (v' ∘ Fin.castSucc)) := by
      intro i
      have h := hv' i.castSucc
      rw [complGate_castSucc, Gate.holds_map, elim_comp_embL] at h
      exact h
    have hlast := (hv' (Fin.last C.size)).mp hout
    rw [complGate_last] at hlast
    have h1 : v' (Fin.castSucc C.out) = false := hlast
    have h2 : v' (Fin.castSucc C.out) = w C.out :=
      C.agree x _ w hv hw d C.out (hd C.out)
    rw [h1, hwout] at h2
    exact absurd h2 (by decide)
  · intro hna
    obtain ⟨v, hv⟩ := C.exists_val x d hd
    have hvo : v C.out = false := by
      cases h : v C.out
      · rfl
      · exact absurd ⟨v, hv, h⟩ hna
    refine ⟨extTrue v, fun i => ?_, extTrue_last v⟩
    induction i using Fin.lastCases with
    | last =>
      rw [complGate_last, extTrue_last]
      show true = true ↔ extTrue v (Fin.castSucc C.out) = false
      exact ⟨fun _ => by rw [extTrue_castSucc, hvo], fun _ => rfl⟩
    | cast j =>
      rw [complGate_castSucc, Gate.holds_map, elim_comp_embL, extTrue_comp,
        extTrue_castSucc]
      exact hv j

theorem tc0_compl {L : Set (List Bool)} (h : InTC0 L) : InTC0 Lᶜ := by
  obtain ⟨d, c, hC⟩ := h
  refine ⟨d + 1, c + 2, fun n => ?_⟩
  obtain ⟨C, hsize, hlev, hacc⟩ := hC n
  refine ⟨C.compl, ?_, ?_, ?_⟩
  · show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    have key : n ^ c ≤ n ^ (c + 2) + 1 := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        cases c <;> simp
      · have := Nat.pow_le_pow_right hpos (show c ≤ c + 2 by omega)
        omega
    omega
  · exact complLevel_bound C d hlev
  · intro x
    rw [compl_accepts C d hlev x, hacc x, Set.mem_compl_iff]

theorem main : Hypothesis → Result := by
  intro h L hL
  have h1 := tc0_compl (h _ hL)
  rwa [compl_compl] at h1

theorem reverse : Result → Hypothesis := by
  intro h L hL
  have h1 : InNEXP Lᶜᶜ := by rwa [compl_compl]
  have h2 := tc0_compl (h _ h1)
  rwa [compl_compl] at h2
