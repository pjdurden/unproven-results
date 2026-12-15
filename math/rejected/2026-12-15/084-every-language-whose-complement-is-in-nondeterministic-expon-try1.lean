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
/-- The complement of a language. -/
def compl (L : Set (List Bool)) : Set (List Bool) := {x | x ∉ L}

/-- Every language whose complement is in nondeterministic exponential time has
polynomial-size, constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ L : Set (List Bool), InNEXP (compl L) → InTC0 L

-- @@ Proof
lemma compl_compl_eq (L : Set (List Bool)) : compl (compl L) = L := by
  ext y; simp [compl]

lemma bool_ext_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

lemma size_bound (n c : ℕ) : n ^ c + c + 1 ≤ n ^ (c + 2) + (c + 2) := by
  have h : n ^ c ≤ n ^ (c + 2) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases c with _ | c
      · norm_num
      · simp [pow_succ]
    · have := Nat.pow_le_pow_right hn (show c ≤ c + 2 by omega)
      omega
  omega

/-- Relabel the wires of a gate. -/
def Gate.map {W V : Type} [DecidableEq V] (f : W → V) : Gate W → Gate V
  | .neg w => .neg (f w)
  | .conj S => .conj (S.image f)
  | .disj S => .disj (S.image f)
  | .thr k S => .thr k (S.image f)

lemma Gate.wires_map {W V : Type} [DecidableEq V] (f : W → V) (g : Gate W) :
    (g.map f).wires = g.wires.image f := by
  cases g <;> simp [Gate.map, Gate.wires]

lemma Gate.holds_congr {W : Type} {u u' : W → Bool} (g : Gate W)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
      have hw : u w = u' w := h w (Finset.mem_singleton_self w)
      simp only [Gate.holds, hw]
  | conj S =>
      simp only [Gate.holds]
      constructor
      · intro H w hw; rw [← h w hw]; exact H w hw
      · intro H w hw; rw [h w hw]; exact H w hw
  | disj S =>
      simp only [Gate.holds]
      constructor
      · rintro ⟨w, hw, hu⟩; exact ⟨w, hw, by rw [← h w hw]; exact hu⟩
      · rintro ⟨w, hw, hu⟩; exact ⟨w, hw, by rw [h w hw]; exact hu⟩
  | thr k S =>
      have hfil : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) := by
        ext w
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hw, hu⟩; exact ⟨hw, by rw [← h w hw]; exact hu⟩
        · rintro ⟨hw, hu⟩; exact ⟨hw, by rw [h w hw]; exact hu⟩
      simp only [Gate.holds, hfil]

lemma Gate.holds_map {W V : Type} [DecidableEq V] {f : W → V}
    (hf : Function.Injective f) (u : V → Bool) (g : Gate W) :
    (g.map f).holds u ↔ g.holds (fun w => u (f w)) := by
  cases g with
  | neg w => exact Iff.rfl
  | conj S =>
      simp only [Gate.map, Gate.holds]
      constructor
      · intro H w hw; exact H (f w) (Finset.mem_image_of_mem f hw)
      · intro H v hv
        obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv
        rw [← hwv]; exact H w hw
  | disj S =>
      simp only [Gate.map, Gate.holds]
      constructor
      · rintro ⟨v, hv, hu⟩
        obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv
        exact ⟨w, hw, by rw [hwv]; exact hu⟩
      · rintro ⟨w, hw, hu⟩
        exact ⟨f w, Finset.mem_image_of_mem f hw, hu⟩
  | thr k S =>
      simp only [Gate.map, Gate.holds]
      have hset : (S.image f).filter (fun w => u w = true)
          = (S.filter (fun w => u (f w) = true)).image f := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hu⟩; exact ⟨w, ⟨hw, hu⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hu⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, hu⟩
      rw [hset, Finset.card_image_of_injective _ hf]

/-- The classical Boolean value of a gate under a valuation. -/
def Gate.bval {W : Type} (u : W → Bool) (g : Gate W) : Bool :=
  @decide (g.holds u) (Classical.propDecidable _)

lemma Gate.bval_eq_true {W : Type} (u : W → Bool) (g : Gate W) :
    g.bval u = true ↔ g.holds u := by
  simp [Gate.bval]

lemma Gate.bval_congr {W : Type} {u u' : W → Bool} (g : Gate W)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.bval u = g.bval u' :=
  bool_ext_of_iff ((g.bval_eq_true u).trans ((g.holds_congr h).trans
    (g.bval_eq_true u').symm))

/-- A valuation consistent with every gate. -/
def ThrCircuit.Consistent {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) : Prop :=
  ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)

lemma ThrCircuit.unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    {v w : Fin C.size → Bool} (hv : C.Consistent x v) (hw : C.Consistent x w) : v = w := by
  have key : ∀ m : ℕ, ∀ i : Fin C.size, C.level i < m → v i = w i := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have hagree : ∀ s ∈ (C.gate i).wires, Sum.elim x v s = Sum.elim x w s := by
        rintro (a | j) hs
        · rfl
        · exact ih j (lt_of_lt_of_le (C.level_lt i j hs) (Nat.lt_succ_iff.1 hi))
      have hiff : v i = true ↔ w i = true :=
        (hv i).trans (((C.gate i).holds_congr hagree).trans (hw i).symm)
      exact bool_ext_of_iff hiff
  funext i
  exact key (C.level i + 1) i (Nat.lt_succ_self _)

/-- Stagewise recomputation of all gate values. -/
def ThrCircuit.approx {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (m : ℕ) :
    Fin C.size → Bool :=
  Nat.rec (motive := fun _ => Fin C.size → Bool) (fun _ => false)
    (fun _ prev i => (C.gate i).bval (Sum.elim x prev)) m

lemma ThrCircuit.approx_succ_apply {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (m : ℕ)
    (i : Fin C.size) :
    C.approx x (m + 1) i = (C.gate i).bval (Sum.elim x (C.approx x m)) := rfl

lemma ThrCircuit.approx_stable {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∀ m : ℕ, ∀ i : Fin C.size, C.level i < m →
      C.approx x (m + 1) i = C.approx x m i := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    have hagree : ∀ s ∈ (C.gate i).wires,
        Sum.elim x (C.approx x (m + 1)) s = Sum.elim x (C.approx x m) s := by
      rintro (a | j) hs
      · rfl
      · exact ih j (lt_of_lt_of_le (C.level_lt i j hs) (Nat.lt_succ_iff.1 hi))
    rw [C.approx_succ_apply x (m + 1) i, C.approx_succ_apply x m i]
    exact (C.gate i).bval_congr hagree

lemma ThrCircuit.approx_spec {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∀ m : ℕ, ∀ i : Fin C.size, C.level i < m →
      (C.approx x m i = true ↔ (C.gate i).holds (Sum.elim x (C.approx x m))) := by
  intro m
  cases m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m =>
    intro i hi
    have hagree : ∀ s ∈ (C.gate i).wires,
        Sum.elim x (C.approx x (m + 1)) s = Sum.elim x (C.approx x m) s := by
      rintro (a | j) hs
      · rfl
      · exact C.approx_stable x m j
          (lt_of_lt_of_le (C.level_lt i j hs) (Nat.lt_succ_iff.1 hi))
    rw [(C.gate i).holds_congr hagree, C.approx_succ_apply x m i]
    exact (C.gate i).bval_eq_true _

lemma ThrCircuit.exists_consistent {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∃ v, C.Consistent x v := by
  refine ⟨C.approx x (Finset.univ.sup C.level + 1), ?_⟩
  intro i
  exact C.approx_spec x _ i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))

lemma sum_map_castSucc_inj {n s : ℕ} :
    Function.Injective (Sum.map (id : Fin n → Fin n) (Fin.castSucc : Fin s → Fin (s + 1))) := by
  rintro (a | i) (b | j) h <;> simp only [Sum.map_inl, Sum.map_inr] at h <;> simp_all

/-- Negate a threshold circuit: one extra gate on top. -/
def ThrCircuit.cnot {n : ℕ} (C : ThrCircuit n) : ThrCircuit n where
  size := C.size + 1
  gate := Fin.lastCases (Gate.neg (Sum.inr (Fin.castSucc C.out)))
    (fun i => (C.gate i).map (Sum.map id Fin.castSucc))
  out := Fin.last C.size
  level := Fin.lastCases (Finset.univ.sup C.level + 1) (fun i => C.level i)
  level_lt := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      intro j hj
      simp only [Fin.lastCases_last, Gate.wires, Finset.mem_singleton, Sum.inr.injEq] at hj
      subst hj
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ C.out))
    | cast i =>
      intro j hj
      simp only [Fin.lastCases_castSucc, Gate.wires_map, Finset.mem_image] at hj
      obtain ⟨s, hs, hsj⟩ := hj
      cases s with
      | inl a => exact absurd hsj (by simp)
      | inr j0 =>
        simp only [Sum.map_inr, Sum.inr.injEq] at hsj
        subst hsj
        simp only [Fin.lastCases_castSucc]
        exact C.level_lt i j0 hs

lemma ThrCircuit.cnot_gate_last {n : ℕ} (C : ThrCircuit n) :
    C.cnot.gate (Fin.last C.size) = Gate.neg (Sum.inr (Fin.castSucc C.out)) := by
  simp [ThrCircuit.cnot]

lemma ThrCircuit.cnot_gate_cast {n : ℕ} (C : ThrCircuit n) (i : Fin C.size) :
    C.cnot.gate (Fin.castSucc i) = (C.gate i).map (Sum.map id Fin.castSucc) := by
  simp [ThrCircuit.cnot]

lemma ThrCircuit.cnot_holds_last {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin (C.size + 1) → Bool) :
    (C.cnot.gate (Fin.last C.size)).holds (Sum.elim x v')
      ↔ v' (Fin.castSucc C.out) = false :=
  Iff.of_eq (congrArg (fun g => Gate.holds (Sum.elim x v') g) C.cnot_gate_last)

lemma ThrCircuit.cnot_holds_cast {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin (C.size + 1) → Bool) (i : Fin C.size) :
    (C.cnot.gate (Fin.castSucc i)).holds (Sum.elim x v')
      ↔ (C.gate i).holds (Sum.elim x (fun j => v' (Fin.castSucc j))) := by
  have e0 : (C.cnot.gate (Fin.castSucc i)).holds (Sum.elim x v')
      ↔ ((C.gate i).map (Sum.map id Fin.castSucc)).holds (Sum.elim x v') :=
    Iff.of_eq (congrArg (fun g => Gate.holds (Sum.elim x v') g) (C.cnot_gate_cast i))
  have hfun : (fun w : Fin n ⊕ Fin C.size =>
      Sum.elim x v' (Sum.map (id : Fin n → Fin n) Fin.castSucc w))
      = Sum.elim x (fun j => v' (Fin.castSucc j)) := by
    funext w; cases w <;> rfl
  exact e0.trans ((Gate.holds_map sum_map_castSucc_inj (Sum.elim x v') (C.gate i)).trans
    (Iff.of_eq (congrArg (fun u => Gate.holds u (C.gate i)) hfun)))

lemma ThrCircuit.cnot_restrict {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin (C.size + 1) → Bool)
    (h : ∀ i : Fin (C.size + 1), v' i = true ↔ (C.cnot.gate i).holds (Sum.elim x v')) :
    C.Consistent x (fun i => v' (Fin.castSucc i)) := fun i =>
  (h (Fin.castSucc i)).trans (C.cnot_holds_cast x v' i)

lemma ThrCircuit.cnot_extend {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v : Fin C.size → Bool) (hv : C.Consistent x v) (hvout : v C.out = false) :
    ∀ i : Fin (C.size + 1),
      (Fin.lastCases (motive := fun _ => Bool) true v) i = true ↔
        (C.cnot.gate i).holds (Sum.elim x (Fin.lastCases (motive := fun _ => Bool) true v)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    have hcast : (Fin.lastCases (motive := fun _ => Bool) true v) (Fin.castSucc C.out) = false := by
      rw [Fin.lastCases_castSucc]; exact hvout
    have hR := (C.cnot_holds_last x (Fin.lastCases (motive := fun _ => Bool) true v)).2 hcast
    rw [Fin.lastCases_last]
    exact ⟨fun _ => hR, fun _ => rfl⟩
  | cast i =>
    have hfun : (fun j => (Fin.lastCases (motive := fun _ => Bool) true v) (Fin.castSucc j)) = v := by
      funext j; simp
    have h1 : (C.gate i).holds (Sum.elim x
        (fun j => (Fin.lastCases (motive := fun _ => Bool) true v) (Fin.castSucc j)))
        ↔ (C.gate i).holds (Sum.elim x v) :=
      Iff.of_eq (congrArg (fun w => Gate.holds (Sum.elim x w) (C.gate i)) hfun)
    have h2 : (Fin.lastCases (motive := fun _ => Bool) true v) (Fin.castSucc i) = v i := by simp
    rw [h2]
    exact (hv i).trans (h1.symm.trans
      (C.cnot_holds_cast x (Fin.lastCases (motive := fun _ => Bool) true v) i).symm)

lemma ThrCircuit.cnot_accepts {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    C.cnot.Accepts x ↔ ¬ C.Accepts x := by
  constructor
  · rintro ⟨v', hcons, hout⟩ ⟨w, hw, hwout⟩
    have hcons' : ∀ i : Fin (C.size + 1),
        v' i = true ↔ (C.cnot.gate i).holds (Sum.elim x v') := hcons
    have hv : C.Consistent x (fun i => v' (Fin.castSucc i)) := C.cnot_restrict x v' hcons'
    have hwv : w = fun i => v' (Fin.castSucc i) := C.unique x hw hv
    have hlast : v' (Fin.last C.size) = true := hout
    have h3 : v' (Fin.castSucc C.out) = false :=
      (C.cnot_holds_last x v').1 ((hcons' (Fin.last C.size)).1 hlast)
    have h4 : v' (Fin.castSucc C.out) = true := by
      have hcopy := hwout
      rw [hwv] at hcopy
      exact hcopy
    exact Bool.noConfusion (h4.symm.trans h3)
  · intro hna
    obtain ⟨v, hv⟩ := C.exists_consistent x
    have hvout : v C.out = false := by
      cases hvo : v C.out
      · rfl
      · exact absurd ⟨v, hv, hvo⟩ hna
    refine ⟨Fin.lastCases (motive := fun _ => Bool) true v, C.cnot_extend x v hv hvout, ?_⟩
    show (Fin.lastCases (motive := fun _ => Bool) true v) (Fin.last C.size) = true
    simp

lemma tc0_compl {L : Set (List Bool)} (h : InTC0 L) : InTC0 (compl L) := by
  obtain ⟨d, c, hC⟩ := h
  refine ⟨d + 2, c + 2, ?_⟩
  intro n
  obtain ⟨C, hsize, hlevel, hacc⟩ := hC n
  refine ⟨C.cnot, ?_, ?_, ?_⟩
  · have h2 := size_bound n c
    show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    omega
  · intro i
    induction i using Fin.lastCases with
    | last =>
      have hsup : Finset.univ.sup C.level ≤ d :=
        Finset.sup_le (fun i _ => le_of_lt (hlevel i))
      have hl : C.cnot.level (Fin.last C.size) = Finset.univ.sup C.level + 1 := by
        simp [ThrCircuit.cnot]
      omega
    | cast i =>
      have hi : C.cnot.level (Fin.castSucc i) = C.level i := by simp [ThrCircuit.cnot]
      have := hlevel i
      omega
  · intro x
    rw [C.cnot_accepts x, hacc x]
    simp [compl]

theorem main : Hypothesis → Result := by
  intro H L hL
  have h2 : InTC0 (compl L) := H (compl L) hL
  rw [← compl_compl_eq L]
  exact tc0_compl h2

theorem reverse : Result → Hypothesis := by
  intro R L hL
  have h1 : InNEXP (compl (compl L)) := by rw [compl_compl_eq]; exact hL
  have h2 : InTC0 (compl L) := R (compl L) h1
  rw [← compl_compl_eq L]
  exact tc0_compl h2
