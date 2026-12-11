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
/-- `L` is in coNEXP: its complement is accepted by an exponential-time NTM. -/
def InCoNEXP (L : Set (List Bool)) : Prop := InNEXP Lᶜ

/-- Every coNEXP language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InCoNEXP L → InTC0 L

-- @@ Proof
theorem bool_eq_of_iff {p q : Bool} (h : p = true ↔ q = true) : p = q := by
  revert h
  cases p <;> cases q <;> simp

theorem holds_congr {W : Type} (g : Gate W) (u u' : W → Bool)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    have h' : u w = u' w := h w (Finset.mem_singleton_self w)
    show u w = false ↔ u' w = false
    rw [h']
  | conj S =>
    have h' : ∀ w ∈ S, u w = u' w := h
    show (∀ w ∈ S, u w = true) ↔ (∀ w ∈ S, u' w = true)
    constructor
    · intro H w hw; rw [← h' w hw]; exact H w hw
    · intro H w hw; rw [h' w hw]; exact H w hw
  | disj S =>
    have h' : ∀ w ∈ S, u w = u' w := h
    show (∃ w ∈ S, u w = true) ↔ (∃ w ∈ S, u' w = true)
    constructor
    · rintro ⟨w, hw, hu⟩; exact ⟨w, hw, by rw [← h' w hw]; exact hu⟩
    · rintro ⟨w, hw, hu⟩; exact ⟨w, hw, by rw [h' w hw]; exact hu⟩
  | thr k S =>
    have h' : ∀ w ∈ S, u w = u' w := h
    show k ≤ (S.filter (fun w => u w = true)).card ↔ k ≤ (S.filter (fun w => u' w = true)).card
    have hf : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h' w hw])
    rw [hf]

/-- One round of gate evaluation. -/
def evalStep {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (v : Fin C.size → Bool) :
    Fin C.size → Bool :=
  fun i => @decide ((C.gate i).holds (Sum.elim x v)) (Classical.propDecidable _)

theorem evalStep_eq_true {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (v : Fin C.size → Bool)
    (i : Fin C.size) : evalStep C x v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  show @decide ((C.gate i).holds (Sum.elim x v)) (Classical.propDecidable _) = true ↔ _
  first
  | exact @decide_eq_true_iff _ (Classical.propDecidable _)
  | exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))
  | exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem evalStep_congr {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (a b : Fin C.size → Bool)
    (i : Fin C.size) (h : ∀ j, C.level j < C.level i → a j = b j) :
    evalStep C x a i = evalStep C x b i := by
  apply bool_eq_of_iff
  rw [evalStep_eq_true, evalStep_eq_true]
  apply holds_congr
  intro w hw
  cases w with
  | inl y => rfl
  | inr j => exact h j (C.level_lt i j hw)

/-- Iterated evaluation. -/
def iterEval {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (v0 : Fin C.size → Bool) :
    ℕ → Fin C.size → Bool
  | 0 => v0
  | t + 1 => evalStep C x (iterEval C x v0 t)

theorem iterate_stable {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (v0 : Fin C.size → Bool) :
    ∀ m : ℕ, ∀ i, C.level i < m → ∀ k : ℕ,
      iterEval C x v0 (m + k) i = iterEval C x v0 m i := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi k
    have e1 : m + 1 + k = (m + k) + 1 := by omega
    rw [e1]
    show evalStep C x (iterEval C x v0 (m + k)) i = evalStep C x (iterEval C x v0 m) i
    apply evalStep_congr
    intro j hj
    exact ih j (by omega) k

theorem exists_consistent {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d)
    (x : Fin n → Bool) :
    ∃ v : Fin C.size → Bool, ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  refine ⟨iterEval C x (fun _ => false) d, fun i => ?_⟩
  have h1 := iterate_stable C x (fun _ => false) d i (hd i) 1
  have h2 : iterEval C x (fun _ => false) (d + 1) i
      = evalStep C x (iterEval C x (fun _ => false) d) i := rfl
  have h3 : iterEval C x (fun _ => false) d i
      = evalStep C x (iterEval C x (fun _ => false) d) i := h1.symm.trans h2
  rw [h3, evalStep_eq_true]

theorem consistent_unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v w : Fin C.size → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v))
    (hw : ∀ i, w i = true ↔ (C.gate i).holds (Sum.elim x w)) : v = w := by
  have key : ∀ m : ℕ, ∀ i, C.level i < m → v i = w i := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have hh : (C.gate i).holds (Sum.elim x v) ↔ (C.gate i).holds (Sum.elim x w) := by
        apply holds_congr
        intro u hu
        cases u with
        | inl y => rfl
        | inr j => exact ih j (by have := C.level_lt i j hu; omega)
      exact bool_eq_of_iff ((hv i).trans (hh.trans (hw i).symm))
  funext i
  exact key (C.level i + 1) i (Nat.lt_succ_self _)

/-- Relabel gates along an embedding of wires. -/
def Gate.mapE {W V : Type} (f : W ↪ V) : Gate W → Gate V
  | .neg w => .neg (f w)
  | .conj S => .conj (S.map f)
  | .disj S => .disj (S.map f)
  | .thr k S => .thr k (S.map f)

theorem mapE_wires {W V : Type} (f : W ↪ V) (g : Gate W) :
    (g.mapE f).wires = g.wires.map f := by
  cases g <;> simp [Gate.mapE, Gate.wires]

theorem holds_mapE {W V : Type} (f : W ↪ V) (u : V → Bool) (g : Gate W) :
    (g.mapE f).holds u ↔ g.holds (u ∘ f) := by
  cases g with
  | neg w => exact Iff.rfl
  | conj S => simp [Gate.mapE, Gate.holds]
  | disj S => simp [Gate.mapE, Gate.holds]
  | thr k S =>
    show k ≤ ((S.map f).filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => (u ∘ f) w = true)).card
    first
    | (rw [Finset.filter_map, Finset.card_map]; rfl)
    | simp [Finset.filter_map, Function.comp_def]

/-- Embedding of old wires into the wires of the enlarged circuit. -/
def liftEmb (n s : ℕ) : (Fin n ⊕ Fin s) ↪ (Fin n ⊕ Fin (s + 1)) :=
  ⟨Sum.map id Fin.castSucc, by
    intro a b h
    cases a <;> cases b <;> simp_all [Fin.castSucc_inj]⟩

theorem liftEmb_inl (n s : ℕ) (y : Fin n) :
    liftEmb n s (Sum.inl y) = Sum.inl y := rfl

theorem liftEmb_inr (n s : ℕ) (k : Fin s) :
    liftEmb n s (Sum.inr k) = Sum.inr k.castSucc := rfl

theorem elim_lift {n s : ℕ} (x : Fin n → Bool) (v' : Fin (s + 1) → Bool) :
    Sum.elim x v' ∘ ⇑(liftEmb n s) = Sum.elim x (fun j => v' j.castSucc) := by
  funext w
  cases w with
  | inl y => rfl
  | inr k => rfl

/-- The circuit with one extra negation gate on top of the output. -/
def negCircuit {n : ℕ} (C : ThrCircuit n) : ThrCircuit n where
  size := C.size + 1
  gate := Fin.snoc (α := fun _ => Gate (Fin n ⊕ Fin (C.size + 1)))
    (fun j => (C.gate j).mapE (liftEmb n C.size)) (Gate.neg (Sum.inr C.out.castSucc))
  out := Fin.last C.size
  level := Fin.snoc (α := fun _ => ℕ) (fun j => C.level j) (C.level C.out + 1)
  level_lt := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last] at hij
      have hj : j = C.out.castSucc := by
        have hm : (Sum.inr j : Fin n ⊕ Fin (C.size + 1)) = Sum.inr C.out.castSucc :=
          Finset.mem_singleton.mp hij
        exact Sum.inr.inj hm
      subst hj
      rw [Fin.snoc_last, Fin.snoc_castSucc]
      exact Nat.lt_succ_self _
    | cast i =>
      rw [Fin.snoc_castSucc, mapE_wires, Finset.mem_map] at hij
      obtain ⟨w, hw, hwj⟩ := hij
      cases w with
      | inl y =>
        rw [liftEmb_inl] at hwj
        exact absurd hwj Sum.inl_ne_inr
      | inr k =>
        rw [liftEmb_inr] at hwj
        have hk : k.castSucc = j := Sum.inr.inj hwj
        subst hk
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact C.level_lt i k hw

theorem neg_gate_castSucc {n : ℕ} (C : ThrCircuit n) (i : Fin C.size) :
    (negCircuit C).gate i.castSucc = (C.gate i).mapE (liftEmb n C.size) := by
  first
  | simp [negCircuit]
  | (simp only [negCircuit]; exact Fin.snoc_castSucc _ _ _)

theorem neg_gate_last {n : ℕ} (C : ThrCircuit n) :
    (negCircuit C).gate (Fin.last C.size) = Gate.neg (Sum.inr C.out.castSucc) := by
  first
  | simp [negCircuit]
  | (simp only [negCircuit]; exact Fin.snoc_last _ _)

theorem neg_level_castSucc {n : ℕ} (C : ThrCircuit n) (i : Fin C.size) :
    (negCircuit C).level i.castSucc = C.level i := by
  first
  | simp [negCircuit]
  | (simp only [negCircuit]; exact Fin.snoc_castSucc _ _ _)

theorem neg_level_last {n : ℕ} (C : ThrCircuit n) :
    (negCircuit C).level (Fin.last C.size) = C.level C.out + 1 := by
  first
  | simp [negCircuit]
  | (simp only [negCircuit]; exact Fin.snoc_last _ _)

theorem neg_holds_castSucc {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin (C.size + 1) → Bool) (i : Fin C.size) :
    ((negCircuit C).gate i.castSucc).holds (Sum.elim x v') ↔
      (C.gate i).holds (Sum.elim x (fun j => v' j.castSucc)) := by
  rw [neg_gate_castSucc]
  exact (holds_mapE _ _ _).trans
    (Iff.of_eq (congrArg (fun u => (C.gate i).holds u) (elim_lift x v')))

theorem neg_holds_last {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin (C.size + 1) → Bool) :
    ((negCircuit C).gate (Fin.last C.size)).holds (Sum.elim x v') ↔
      v' C.out.castSucc = false := by
  rw [neg_gate_last]
  exact Iff.rfl

theorem negCircuit_consistent_iff {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin (C.size + 1) → Bool) :
    (∀ i : Fin (negCircuit C).size,
        v' i = true ↔ ((negCircuit C).gate i).holds (Sum.elim x v')) ↔
    ((∀ i : Fin C.size, v' i.castSucc = true ↔
        (C.gate i).holds (Sum.elim x (fun j => v' j.castSucc))) ∧
      (v' (Fin.last C.size) = true ↔ v' C.out.castSucc = false)) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · exact (h i.castSucc).trans (neg_holds_castSucc C x v' i)
    · exact (h (Fin.last C.size)).trans (neg_holds_last C x v')
  · rintro ⟨h1, h2⟩ i
    change Fin (C.size + 1) at i
    induction i using Fin.lastCases with
    | last => exact h2.trans (neg_holds_last C x v').symm
    | cast i => exact (h1 i).trans (neg_holds_castSucc C x v' i).symm

theorem negCircuit_accepts {n : ℕ} (C : ThrCircuit n) (d : ℕ) (hd : ∀ i, C.level i < d)
    (x : Fin n → Bool) : (negCircuit C).Accepts x ↔ ¬ C.Accepts x := by
  constructor
  · rintro ⟨v', hv', hout⟩ ⟨w, hw, hwout⟩
    have hc := (negCircuit_consistent_iff C x v').1 hv'
    have hvw := consistent_unique C x w (fun j => v' j.castSucc) hw hc.1
    have h2 : v' C.out.castSucc = false := hc.2.1 hout
    have h4 : v' C.out.castSucc = true := (congrFun hvw C.out).symm.trans hwout
    exact absurd (h2.symm.trans h4) (by decide)
  · intro hna
    obtain ⟨v, hv⟩ := exists_consistent C d hd x
    have hvout : v C.out = false := by
      cases hb : v C.out
      · rfl
      · exact (hna ⟨v, hv, hb⟩).elim
    refine ⟨Fin.snoc (α := fun _ => Bool) v (!v C.out), ?_, ?_⟩
    · apply (negCircuit_consistent_iff C x _).2
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Fin.snoc_castSucc]
        exact hv i
      · simp [Fin.snoc_last, Fin.snoc_castSucc, hvout]
    · show Fin.snoc (α := fun _ => Bool) v (!v C.out) (Fin.last C.size) = true
      simp [hvout]

theorem tc0_compl {L : Set (List Bool)} (h : InTC0 L) : InTC0 Lᶜ := by
  obtain ⟨d, c, hC⟩ := h
  refine ⟨d + 1, c + 2, fun n => ?_⟩
  obtain ⟨C, hsize, hlev, hacc⟩ := hC n
  refine ⟨negCircuit C, ?_, ?_, ?_⟩
  · have h1 : n ^ c ≤ n ^ (c + 2) + 1 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; cases c <;> simp
      · have := Nat.pow_le_pow_right hn (show c ≤ c + 2 by omega); omega
    show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    omega
  · intro i
    change Fin (C.size + 1) at i
    induction i using Fin.lastCases with
    | last => rw [neg_level_last]; have := hlev C.out; omega
    | cast j => rw [neg_level_castSucc]; have := hlev j; omega
  · intro x
    rw [Set.mem_compl_iff, ← hacc x]
    exact negCircuit_accepts C d hlev x

theorem main : Hypothesis → Result := by
  intro H L hL
  have h1 : InTC0 Lᶜ := H Lᶜ hL
  have h2 := tc0_compl h1
  rwa [compl_compl] at h2

theorem reverse : Result → Hypothesis := by
  intro R L hL
  have h1 : InNEXP (Lᶜ)ᶜ := by rwa [compl_compl]
  have h3 := tc0_compl (R Lᶜ h1)
  rwa [compl_compl] at h3
