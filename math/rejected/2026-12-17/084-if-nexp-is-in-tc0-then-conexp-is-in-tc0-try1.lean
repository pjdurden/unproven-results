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
/-- coNEXP: `x ∈ L` iff no computation path of an exponential-time NTM accepts `x`. -/
def InCoNEXP (L : Set (List Bool)) : Prop :=
  ∃ (M : NTM) (k : ℕ), ∀ x : List Bool,
    (∀ (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c → t ≤ 2 ^ (x.length ^ k + k)) ∧
    (x ∈ L ↔ ¬ M.Accepts x)

/-- Every coNEXP language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InCoNEXP L → InTC0 L

-- @@ Proof
def Gate.map {W V : Type} (e : W ↪ V) : Gate W → Gate V
  | .neg w => .neg (e w)
  | .conj S => .conj (S.map e)
  | .disj S => .disj (S.map e)
  | .thr k S => .thr k (S.map e)

theorem Gate.wires_map {W V : Type} (e : W ↪ V) (g : Gate W) :
    (g.map e).wires = g.wires.map e := by
  cases g <;> simp [Gate.map, Gate.wires]

theorem Gate.holds_map {W V : Type} (e : W ↪ V) (g : Gate W) (u : V → Bool) :
    (g.map e).holds u ↔ g.holds (u ∘ e) := by
  cases g <;> simp [Gate.map, Gate.holds, Finset.filter_map, Finset.card_map, Function.comp_def]

theorem Gate.holds_congr {W : Type} (g : Gate W) (u u' : W → Bool)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    have hw : u w = u' w := h w (by simp [Gate.wires])
    simp only [Gate.holds, hw]
  | conj S =>
    simp only [Gate.wires] at h
    simp only [Gate.holds]
    exact forall_congr' (fun w => imp_congr_right (fun hw => by rw [h w hw]))
  | disj S =>
    simp only [Gate.wires] at h
    simp only [Gate.holds]
    exact exists_congr (fun w => and_congr_right (fun hw => by rw [h w hw]))
  | thr k S =>
    simp only [Gate.wires] at h
    simp only [Gate.holds]
    have heq : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h w hw])
    rw [heq]

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

def liftEmb (n s : ℕ) : Fin n ⊕ Fin s ↪ Fin n ⊕ Fin (s + 1) :=
  ⟨Sum.map id Fin.castSucc, by rintro (a | a) (b | b) h <;> simp_all⟩

theorem liftEmb_apply (n s : ℕ) (w : Fin n ⊕ Fin s) :
    liftEmb n s w = Sum.map id Fin.castSucc w := rfl

theorem elim_comp_lift {n s : ℕ} (x : Fin n → Bool) (V : Fin (s + 1) → Bool) :
    (Sum.elim x V) ∘ (liftEmb n s) = Sum.elim x (fun j => V j.castSucc) := by
  funext w
  cases w <;> rfl

def ThrCircuit.Consistent {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) : Prop :=
  ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)

open Classical in
def ThrCircuit.step {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) : Fin C.size → Bool :=
  fun i => decide ((C.gate i).holds (Sum.elim x v))

theorem ThrCircuit.step_eq_true {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) (i : Fin C.size) :
    C.step x v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  simp [ThrCircuit.step]

def ThrCircuit.depthBound {n : ℕ} (C : ThrCircuit n) : ℕ :=
  Finset.univ.sup C.level + 1

theorem ThrCircuit.level_lt_depthBound {n : ℕ} (C : ThrCircuit n) (i : Fin C.size) :
    C.level i < C.depthBound := by
  show C.level i < Finset.univ.sup C.level + 1
  exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))

theorem ThrCircuit.iter_agree {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∀ (k : ℕ) (u u' : Fin C.size → Bool) (i : Fin C.size), C.level i < k →
      (C.step x)^[k] u i = (C.step x)^[k] u' i := by
  intro k
  induction k with
  | zero => intro u u' i h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro u u' i h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply bool_ext
    rw [ThrCircuit.step_eq_true, ThrCircuit.step_eq_true]
    apply Gate.holds_congr
    intro w hw
    cases w with
    | inl a => rfl
    | inr j =>
      exact ih u u' j (by have := C.level_lt i j hw; omega)

theorem ThrCircuit.exists_fixed {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∃ v, C.step x v = v := by
  refine ⟨(C.step x)^[C.depthBound] (fun _ => false), ?_⟩
  funext i
  have h1 : C.step x ((C.step x)^[C.depthBound] (fun _ => false)) =
      (C.step x)^[C.depthBound] (C.step x (fun _ => false)) :=
    (Function.iterate_succ_apply' (C.step x) C.depthBound (fun _ => false)).symm.trans
      (Function.iterate_succ_apply (C.step x) C.depthBound (fun _ => false))
  exact (congrFun h1 i).trans (C.iter_agree x _ _ _ i (C.level_lt_depthBound i))

theorem ThrCircuit.fixed_unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    {v w : Fin C.size → Bool} (hv : C.step x v = v) (hw : C.step x w = w) : v = w := by
  funext i
  have h1 := congrFun (Function.iterate_fixed hv C.depthBound) i
  have h2 := congrFun (Function.iterate_fixed hw C.depthBound) i
  exact h1.symm.trans ((C.iter_agree x C.depthBound v w i (C.level_lt_depthBound i)).trans h2)

theorem ThrCircuit.consistent_iff_fixed {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) : C.Consistent x v ↔ C.step x v = v := by
  unfold ThrCircuit.Consistent
  constructor
  · intro h
    funext i
    apply bool_ext
    rw [ThrCircuit.step_eq_true]
    exact (h i).symm
  · intro h i
    rw [← ThrCircuit.step_eq_true, h]

def ThrCircuit.negGate {n : ℕ} (C : ThrCircuit n) :
    Fin (C.size + 1) → Gate (Fin n ⊕ Fin (C.size + 1)) :=
  fun i => Fin.lastCases (motive := fun _ => Gate (Fin n ⊕ Fin (C.size + 1)))
    (Gate.neg (Sum.inr C.out.castSucc)) (fun j => (C.gate j).map (liftEmb n C.size)) i

def ThrCircuit.negLevel {n : ℕ} (C : ThrCircuit n) : Fin (C.size + 1) → ℕ :=
  fun i => Fin.lastCases (motive := fun _ => ℕ) C.depthBound C.level i

theorem ThrCircuit.negGate_last {n : ℕ} (C : ThrCircuit n) :
    C.negGate (Fin.last C.size) = Gate.neg (Sum.inr C.out.castSucc) := by
  simp [ThrCircuit.negGate]

theorem ThrCircuit.negGate_cast {n : ℕ} (C : ThrCircuit n) (i : Fin C.size) :
    C.negGate i.castSucc = (C.gate i).map (liftEmb n C.size) := by
  simp [ThrCircuit.negGate]

theorem ThrCircuit.negLevel_last {n : ℕ} (C : ThrCircuit n) :
    C.negLevel (Fin.last C.size) = C.depthBound := by
  simp [ThrCircuit.negLevel]

theorem ThrCircuit.negLevel_cast {n : ℕ} (C : ThrCircuit n) (i : Fin C.size) :
    C.negLevel i.castSucc = C.level i := by
  simp [ThrCircuit.negLevel]

theorem ThrCircuit.negGate_level_lt {n : ℕ} (C : ThrCircuit n) :
    ∀ i j : Fin (C.size + 1), Sum.inr j ∈ (C.negGate i).wires →
      C.negLevel j < C.negLevel i := by
  intro i j hj
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · rw [ThrCircuit.negGate_cast, Gate.wires_map, Finset.mem_map] at hj
    obtain ⟨w, hw, hwj⟩ := hj
    cases w with
    | inl a => simp [liftEmb_apply] at hwj
    | inr j' =>
      simp only [liftEmb_apply, Sum.map_inr, Sum.inr.injEq] at hwj
      subst hwj
      rw [ThrCircuit.negLevel_cast, ThrCircuit.negLevel_cast]
      exact C.level_lt i j' hw
  · rw [ThrCircuit.negGate_last] at hj
    simp only [Gate.wires, Finset.mem_singleton, Sum.inr.injEq] at hj
    subst hj
    rw [ThrCircuit.negLevel_cast, ThrCircuit.negLevel_last]
    exact C.level_lt_depthBound C.out

def ThrCircuit.negOut {n : ℕ} (C : ThrCircuit n) : ThrCircuit n :=
  { size := C.size + 1
    gate := C.negGate
    out := Fin.last C.size
    level := C.negLevel
    level_lt := C.negGate_level_lt }

theorem ThrCircuit.negLevel_lt {n : ℕ} (C : ThrCircuit n) (d : ℕ)
    (h : ∀ i, C.level i < d) : ∀ i : Fin (C.size + 1), C.negLevel i < d + 1 := by
  intro i
  have hsup : Finset.univ.sup C.level < d :=
    (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (h C.out))).2 (fun b _ => h b)
  have hd : C.depthBound ≤ d := by
    show Finset.univ.sup C.level + 1 ≤ d
    omega
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · rw [ThrCircuit.negLevel_cast]
    exact lt_trans (h i) (Nat.lt_succ_self d)
  · rw [ThrCircuit.negLevel_last]
    exact Nat.lt_succ_of_le hd

theorem ThrCircuit.negOut_accepts {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    C.negOut.Accepts x ↔ ¬ C.Accepts x := by
  show (∃ V : Fin (C.size + 1) → Bool,
      (∀ i, V i = true ↔ (C.negGate i).holds (Sum.elim x V)) ∧ V (Fin.last C.size) = true)
    ↔ ¬ C.Accepts x
  have hcast : ∀ (V : Fin (C.size + 1) → Bool) (i : Fin C.size),
      (C.negGate i.castSucc).holds (Sum.elim x V) ↔
        (C.gate i).holds (Sum.elim x (fun j => V j.castSucc)) := by
    intro V i
    rw [ThrCircuit.negGate_cast, Gate.holds_map, elim_comp_lift]
  constructor
  · rintro ⟨V, hV, hlast⟩ ⟨v', hv', hout⟩
    have hvc : C.Consistent x (fun j => V j.castSucc) :=
      fun i => (hV i.castSucc).trans (hcast V i)
    have heq := C.fixed_unique x ((C.consistent_iff_fixed x _).1 hvc)
      ((C.consistent_iff_fixed x v').1 hv')
    have hl := (hV (Fin.last C.size)).1 hlast
    rw [ThrCircuit.negGate_last] at hl
    have h2 : V C.out.castSucc = v' C.out := congrFun heq C.out
    have h3 : V C.out.castSucc = false := hl
    rw [h2, hout] at h3
    cases h3
  · intro hnot
    obtain ⟨v, hv⟩ := C.exists_fixed x
    have hvc := (C.consistent_iff_fixed x v).2 hv
    have hout : v C.out = false := by
      cases h : v C.out
      · rfl
      · exact (hnot ⟨v, hvc, h⟩).elim
    refine ⟨fun i => Fin.lastCases (motive := fun _ => Bool) true v i, ?_, ?_⟩
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · rw [hcast]
        simp only [Fin.lastCases_castSucc]
        exact hvc i
      · rw [ThrCircuit.negGate_last]
        simp [Gate.holds, hout]
    · simp

theorem pow_aux (n c : ℕ) : n ^ c ≤ n ^ (c + 2) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases c with _ | c
    · simp
    · simp
  · exact le_trans (Nat.pow_le_pow_right hn (by omega)) (Nat.le_add_right _ _)

theorem tc0_compl {L : Set (List Bool)} (h : InTC0 L) : InTC0 Lᶜ := by
  obtain ⟨d, c, hC⟩ := h
  refine ⟨d + 1, c + 2, fun n => ?_⟩
  obtain ⟨C, hsize, hdepth, hacc⟩ := hC n
  refine ⟨C.negOut, ?_, C.negLevel_lt d hdepth, fun x => ?_⟩
  · have := pow_aux n c
    show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    omega
  · rw [ThrCircuit.negOut_accepts, hacc x, Set.mem_compl_iff]

theorem main : Hypothesis → Result := by
  intro H L hL
  obtain ⟨M, k, hM⟩ := hL
  have hN : InNEXP Lᶜ :=
    ⟨M, k, fun x => ⟨(hM x).1, by rw [Set.mem_compl_iff, (hM x).2, not_not]⟩⟩
  have h := tc0_compl (H _ hN)
  rwa [compl_compl] at h

theorem reverse : Result → Hypothesis := by
  intro R L hL
  obtain ⟨M, k, hM⟩ := hL
  have hc : InCoNEXP Lᶜ :=
    ⟨M, k, fun x => ⟨(hM x).1, by rw [Set.mem_compl_iff, (hM x).2]⟩⟩
  have h := tc0_compl (R _ hc)
  rwa [compl_compl] at h
