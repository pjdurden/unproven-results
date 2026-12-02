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
def Result : Prop :=
  (∀ L : Set (List Bool), InNEXP L → InTC0 Lᶜ) ∧
  (∀ L₁ L₂ : Set (List Bool), InNEXP L₁ → InNEXP L₂ → InTC0 (L₁ \ L₂))

-- @@ Proof
/-- Relabel the wires of a gate along an embedding. -/
def Gate.map {W V : Type} (f : W ↪ V) : Gate W → Gate V
  | .neg w => .neg (f w)
  | .conj S => .conj (S.map f)
  | .disj S => .disj (S.map f)
  | .thr k S => .thr k (S.map f)

theorem Gate.map_wires {W V : Type} (f : W ↪ V) (g : Gate W) :
    (g.map f).wires = g.wires.map f := by
  cases g <;> simp [Gate.map, Gate.wires]

theorem Gate.holds_map {W V : Type} (f : W ↪ V) (u : V → Bool) (g : Gate W) :
    (g.map f).holds u ↔ g.holds (u ∘ f) := by
  cases g with
  | neg w => simp [Gate.map, Gate.holds]
  | conj S => simp [Gate.map, Gate.holds]
  | disj S => simp [Gate.map, Gate.holds]
  | thr k S =>
    simp only [Gate.map, Gate.holds]
    rw [Finset.filter_map, Finset.card_map]
    try rfl

theorem Gate.holds_congr {W : Type} (g : Gate W) (u u' : W → Bool)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    simp only [Gate.wires, Finset.mem_singleton, forall_eq] at h
    simp only [Gate.holds, h]
  | conj S =>
    simp only [Gate.wires] at h
    simp only [Gate.holds]
    constructor
    · intro H w hw; rw [← h w hw]; exact H w hw
    · intro H w hw; rw [h w hw]; exact H w hw
  | disj S =>
    simp only [Gate.wires] at h
    simp only [Gate.holds]
    constructor
    · rintro ⟨w, hw, H⟩; exact ⟨w, hw, by rw [← h w hw]; exact H⟩
    · rintro ⟨w, hw, H⟩; exact ⟨w, hw, by rw [h w hw]; exact H⟩
  | thr k S =>
    simp only [Gate.wires] at h
    have hf : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h w hw])
    simp only [Gate.holds, hf]

def Consistent {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (v : Fin C.size → Bool) : Prop :=
  ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)

theorem consistent_unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    {v w : Fin C.size → Bool} (hv : Consistent C x v) (hw : Consistent C x w) : v = w := by
  have key : ∀ m, ∀ i, C.level i < m → v i = w i := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have hc : (C.gate i).holds (Sum.elim x v) ↔ (C.gate i).holds (Sum.elim x w) := by
        apply Gate.holds_congr
        rintro (a | j) hj
        · rfl
        · exact ih j (by have := C.level_lt i j hj; omega)
      exact Bool.eq_iff_iff.2 ((hv i).trans (hc.trans (hw i).symm))
  funext i
  exact key _ i (Nat.lt_succ_self _)

theorem consistent_exists {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∃ v, Consistent C x v := by
  classical
  have key : ∀ m, ∃ v : Fin C.size → Bool, ∀ i, C.level i < m →
      (v i = true ↔ (C.gate i).holds (Sum.elim x v)) := by
    intro m
    induction m with
    | zero => exact ⟨fun _ => false, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih
      let v' : Fin C.size → Bool := fun i =>
        if C.level i < m then v i else decide ((C.gate i).holds (Sum.elim x v))
      have agree : ∀ i, C.level i < m + 1 →
          ((C.gate i).holds (Sum.elim x v') ↔ (C.gate i).holds (Sum.elim x v)) := by
        intro i hi
        apply Gate.holds_congr
        rintro (a | j) hj
        · rfl
        · have := C.level_lt i j hj
          show v' j = v j
          exact if_pos (by omega)
      refine ⟨v', fun i hi => ?_⟩
      rw [agree i hi]
      by_cases h : C.level i < m
      · have e : v' i = v i := if_pos h
        rw [e]; exact hv i h
      · have e : v' i = decide ((C.gate i).holds (Sum.elim x v)) := if_neg h
        rw [e, decide_eq_true_eq]
  obtain ⟨v, hv⟩ := key (Finset.univ.sup C.level + 1)
  exact ⟨v, fun i => hv i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩

def liftE {n : ℕ} {A B : Type} (f : A ↪ B) : (Fin n ⊕ A) ↪ (Fin n ⊕ B) :=
  ⟨Sum.map id f, by
    rintro (a | a) (b | b) h <;> simp at h <;> simp [h]⟩

theorem elim_lift {n : ℕ} {A B : Type} (x : Fin n → Bool) (v : B → Bool) (f : A ↪ B) :
    Sum.elim x v ∘ (liftE (n := n) f) = Sum.elim x (v ∘ f) := by
  funext w; cases w <;> rfl

theorem lift_holds {n : ℕ} {A B : Type} (x : Fin n → Bool) (v : B → Bool) (f : A ↪ B)
    (g : Gate (Fin n ⊕ A)) :
    (g.map (liftE f)).holds (Sum.elim x v) ↔ g.holds (Sum.elim x (v ∘ f)) := by
  rw [Gate.holds_map, elim_lift]

def build {n : ℕ} {G : Type} [Fintype G] [DecidableEq G] (gate : G → Gate (Fin n ⊕ G))
    (out : G) (level : G → ℕ)
    (h : ∀ i j, Sum.inr j ∈ (gate i).wires → level j < level i) : ThrCircuit n where
  size := Fintype.card G
  gate i := (gate ((Fintype.equivFin G).symm i)).map (liftE (Fintype.equivFin G).toEmbedding)
  out := Fintype.equivFin G out
  level i := level ((Fintype.equivFin G).symm i)
  level_lt := by
    intro i j hj
    simp only [Gate.map_wires, Finset.mem_map] at hj
    obtain ⟨w, hw, hwj⟩ := hj
    rcases w with a | k
    · simp [liftE] at hwj
    · simp [liftE] at hwj
      subst hwj
      simpa using h _ _ hw

theorem build_gate_holds {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (gate : G → Gate (Fin n ⊕ G)) (out : G) (level : G → ℕ)
    (h : ∀ i j, Sum.inr j ∈ (gate i).wires → level j < level i) (x : Fin n → Bool)
    (i : G) (u : Fin (Fintype.card G) → Bool) :
    ((build gate out level h).gate (Fintype.equivFin G i)).holds (Sum.elim x u) ↔
      (gate i).holds (Sum.elim x (u ∘ Fintype.equivFin G)) := by
  show ((gate ((Fintype.equivFin G).symm (Fintype.equivFin G i))).map
      (liftE (Fintype.equivFin G).toEmbedding)).holds (Sum.elim x u) ↔ _
  rw [Equiv.symm_apply_apply, lift_holds]
  try rfl

theorem build_gate_holds' {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (gate : G → Gate (Fin n ⊕ G)) (out : G) (level : G → ℕ)
    (h : ∀ i j, Sum.inr j ∈ (gate i).wires → level j < level i) (x : Fin n → Bool)
    (i : G) (v : G → Bool) :
    ((build gate out level h).gate (Fintype.equivFin G i)).holds
        (Sum.elim x (v ∘ (Fintype.equivFin G).symm)) ↔
      (gate i).holds (Sum.elim x v) := by
  rw [build_gate_holds]
  have hc : (v ∘ (Fintype.equivFin G).symm) ∘ (Fintype.equivFin G) = v := by
    funext a; simp
  rw [hc]

theorem build_accepts {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (gate : G → Gate (Fin n ⊕ G)) (out : G) (level : G → ℕ)
    (h : ∀ i j, Sum.inr j ∈ (gate i).wires → level j < level i) (x : Fin n → Bool) :
    (build gate out level h).Accepts x ↔
      ∃ v : G → Bool, (∀ i, v i = true ↔ (gate i).holds (Sum.elim x v)) ∧ v out = true := by
  show (∃ v : Fin (Fintype.card G) → Bool,
      (∀ k, v k = true ↔ ((build gate out level h).gate k).holds (Sum.elim x v)) ∧
        v (Fintype.equivFin G out) = true) ↔ _
  constructor
  · rintro ⟨v, hv, hout⟩
    exact ⟨v ∘ Fintype.equivFin G,
      fun i => (hv (Fintype.equivFin G i)).trans (build_gate_holds gate out level h x i v),
      hout⟩
  · rintro ⟨v, hv, hout⟩
    refine ⟨v ∘ (Fintype.equivFin G).symm, fun k => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := (Fintype.equivFin G).surjective k
      rw [build_gate_holds']
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact hv i
    · simpa using hout

abbrev CG (s1 s2 : ℕ) : Type := Fin s1 ⊕ Fin s2 ⊕ Bool

def emb1 (s1 s2 : ℕ) : Fin s1 ↪ CG s1 s2 := ⟨Sum.inl, Sum.inl_injective⟩

def emb2 (s1 s2 : ℕ) : Fin s2 ↪ CG s1 s2 :=
  ⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩

def cgate {n : ℕ} (C1 C2 : ThrCircuit n) :
    CG C1.size C2.size → Gate (Fin n ⊕ CG C1.size C2.size)
  | Sum.inl i => (C1.gate i).map (liftE (emb1 C1.size C2.size))
  | Sum.inr (Sum.inl j) => (C2.gate j).map (liftE (emb2 C1.size C2.size))
  | Sum.inr (Sum.inr false) => Gate.neg (Sum.inr (Sum.inr (Sum.inl C2.out)))
  | Sum.inr (Sum.inr true) =>
      Gate.conj {Sum.inr (Sum.inl C1.out), Sum.inr (Sum.inr (Sum.inr false))}

def clevel {n : ℕ} (C1 C2 : ThrCircuit n) : CG C1.size C2.size → ℕ
  | Sum.inl i => C1.level i
  | Sum.inr (Sum.inl j) => C2.level j
  | Sum.inr (Sum.inr false) => C2.level C2.out + 1
  | Sum.inr (Sum.inr true) => C1.level C1.out + C2.level C2.out + 2

theorem clevel_lt {n : ℕ} (C1 C2 : ThrCircuit n) :
    ∀ i j, Sum.inr j ∈ (cgate C1 C2 i).wires → clevel C1 C2 j < clevel C1 C2 i := by
  rintro (i | i | b) j hj
  · simp only [cgate, Gate.map_wires, Finset.mem_map] at hj
    obtain ⟨w, hw, hwj⟩ := hj
    rcases w with a | k
    · first
        | exact (Sum.inl_ne_inr hwj).elim
        | cases hwj
        | simp [liftE] at hwj
    · simp [liftE, emb1] at hwj
      subst hwj
      exact C1.level_lt _ _ hw
  · simp only [cgate, Gate.map_wires, Finset.mem_map] at hj
    obtain ⟨w, hw, hwj⟩ := hj
    rcases w with a | k
    · first
        | exact (Sum.inl_ne_inr hwj).elim
        | cases hwj
        | simp [liftE] at hwj
    · simp [liftE, emb2] at hwj
      subst hwj
      exact C2.level_lt _ _ hw
  · cases b
    · simp only [cgate, Gate.wires, Finset.mem_singleton, Sum.inr.injEq] at hj
      subst hj
      exact Nat.lt_succ_self _
    · simp only [cgate, Gate.wires, Finset.mem_insert, Finset.mem_singleton,
        Sum.inr.injEq] at hj
      rcases hj with rfl | rfl
      · show C1.level C1.out < C1.level C1.out + C2.level C2.out + 2
        omega
      · show C2.level C2.out + 1 < C1.level C1.out + C2.level C2.out + 2
        omega

def comb {n : ℕ} (C1 C2 : ThrCircuit n) : ThrCircuit n :=
  build (cgate C1 C2) (Sum.inr (Sum.inr true)) (clevel C1 C2) (clevel_lt C1 C2)

theorem comb_size {n : ℕ} (C1 C2 : ThrCircuit n) :
    (comb C1 C2).size = C1.size + (C2.size + 2) := by
  show Fintype.card (CG C1.size C2.size) = _
  simp only [CG, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]

def cval {s1 s2 : ℕ} (v1 : Fin s1 → Bool) (v2 : Fin s2 → Bool) : CG s1 s2 → Bool
  | Sum.inl i => v1 i
  | Sum.inr (Sum.inl j) => v2 j
  | Sum.inr (Sum.inr _) => true

theorem comb_accepts {n : ℕ} (C1 C2 : ThrCircuit n) (x : Fin n → Bool) :
    (comb C1 C2).Accepts x ↔ C1.Accepts x ∧ ¬ C2.Accepts x := by
  rw [comb, build_accepts]
  constructor
  · rintro ⟨v, hv, hout⟩
    have h1 : Consistent C1 x (v ∘ emb1 C1.size C2.size) := by
      intro i
      have := hv (Sum.inl i)
      simp only [cgate, lift_holds] at this
      exact this
    have h2 : Consistent C2 x (v ∘ emb2 C1.size C2.size) := by
      intro j
      have := hv (Sum.inr (Sum.inl j))
      simp only [cgate, lift_holds] at this
      exact this
    have hc : ∀ w ∈ ({Sum.inr (Sum.inl C1.out), Sum.inr (Sum.inr (Sum.inr false))} :
        Finset (Fin n ⊕ CG C1.size C2.size)), Sum.elim x v w = true :=
      (hv (Sum.inr (Sum.inr true))).1 hout
    have ho1 : v (Sum.inl C1.out) = true := hc _ (Finset.mem_insert_self _ _)
    have hof : v (Sum.inr (Sum.inr false)) = true :=
      hc _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have ho2 : v (Sum.inr (Sum.inl C2.out)) = false := (hv (Sum.inr (Sum.inr false))).1 hof
    refine ⟨⟨_, h1, ho1⟩, ?_⟩
    rintro ⟨w, hw, hwo⟩
    have hu := consistent_unique C2 x hw h2
    rw [hu] at hwo
    have h3 : v (Sum.inr (Sum.inl C2.out)) = true := hwo
    rw [ho2] at h3
    simp at h3
  · rintro ⟨⟨v1, hv1, ho1⟩, hn2⟩
    obtain ⟨v2, hv2⟩ := consistent_exists C2 x
    have ho2 : v2 C2.out = false := by
      cases h : v2 C2.out
      · rfl
      · exact (hn2 ⟨v2, hv2, h⟩).elim
    have e1 : cval v1 v2 ∘ ⇑(emb1 C1.size C2.size) = v1 := funext fun _ => rfl
    have e2 : cval v1 v2 ∘ ⇑(emb2 C1.size C2.size) = v2 := funext fun _ => rfl
    refine ⟨cval v1 v2, ?_, rfl⟩
    rintro (i | j | b)
    · show v1 i = true ↔ _
      simp only [cgate, lift_holds]
      rw [e1]
      exact hv1 i
    · show v2 j = true ↔ _
      simp only [cgate, lift_holds]
      rw [e2]
      exact hv2 j
    · cases b
      · show true = true ↔ v2 C2.out = false
        exact ⟨fun _ => ho2, fun _ => rfl⟩
      · refine ⟨fun _ => ?_, fun _ => rfl⟩
        show ∀ w ∈ ({Sum.inr (Sum.inl C1.out), Sum.inr (Sum.inr (Sum.inr false))} :
          Finset (Fin n ⊕ CG C1.size C2.size)), Sum.elim x (cval v1 v2) w = true
        intro w hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ho1
        · rfl

theorem pow_bound (n a b : ℕ) : n ^ a + n ^ b ≤ n ^ (a + b + 4) + 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rcases n with _ | _ | n
    · have ha : 0 ^ a ≤ 1 :=
        calc 0 ^ a ≤ 1 ^ a := Nat.pow_le_pow_left (Nat.zero_le 1) a
          _ = 1 := one_pow a
      have hb : 0 ^ b ≤ 1 :=
        calc 0 ^ b ≤ 1 ^ b := Nat.pow_le_pow_left (Nat.zero_le 1) b
          _ = 1 := one_pow b
      calc 0 ^ a + 0 ^ b ≤ 1 + 1 := Nat.add_le_add ha hb
        _ = 2 := rfl
        _ ≤ 0 ^ (a + b + 4) + 2 := Nat.le_add_left 2 _
    · simp
    · omega
  · have h1 : n ^ a ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : n ^ b ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 ≤ n ^ 4 :=
      calc 2 ≤ 2 ^ 4 := by norm_num
        _ ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    calc n ^ a + n ^ b ≤ n ^ (a + b) + n ^ (a + b) := Nat.add_le_add h1 h2
      _ = n ^ (a + b) * 2 := by ring
      _ ≤ n ^ (a + b) * n ^ 4 := Nat.mul_le_mul_left _ h4
      _ = n ^ (a + b + 4) := (pow_add n (a + b) 4).symm
      _ ≤ n ^ (a + b + 4) + 2 := Nat.le_add_right _ _

theorem tc0_diff {L1 L2 : Set (List Bool)} (h1 : InTC0 L1) (h2 : InTC0 L2) :
    InTC0 (L1 \ L2) := by
  obtain ⟨d1, c1, H1⟩ := h1
  obtain ⟨d2, c2, H2⟩ := h2
  refine ⟨d1 + d2 + 2, c1 + c2 + 4, fun n => ?_⟩
  obtain ⟨C1, hs1, hl1, ha1⟩ := H1 n
  obtain ⟨C2, hs2, hl2, ha2⟩ := H2 n
  refine ⟨comb C1 C2, ?_, ?_, ?_⟩
  · rw [comb_size]
    have := pow_bound n c1 c2
    omega
  · intro i
    have key : ∀ g, clevel C1 C2 g < d1 + d2 + 2 := by
      have a1 := hl1 C1.out
      have a2 := hl2 C2.out
      rintro (j | j | b)
      · have := hl1 j
        show C1.level j < _
        omega
      · have := hl2 j
        show C2.level j < _
        omega
      · cases b
        · show C2.level C2.out + 1 < _
          omega
        · show C1.level C1.out + C2.level C2.out + 2 < _
          omega
    exact key ((Fintype.equivFin _).symm i)
  · intro x
    rw [comb_accepts, ha1, ha2, Set.mem_diff]

def trivNTM (acc : Set (Fin 1)) : NTM where
  states := 1
  extra := 0
  start := 0
  accepting := acc
  trans := fun _ _ => ∅

theorem triv_step (acc : Set (Fin 1)) (c c' : (trivNTM acc).Cfg) :
    ¬ (trivNTM acc).Step c c' := by
  rintro ⟨q, a, d, h, -⟩
  exact h

theorem triv_reach (acc : Set (Fin 1)) (x : List Bool) (t : ℕ) (c : (trivNTM acc).Cfg)
    (h : (trivNTM acc).Reach t ((trivNTM acc).init x) c) : t = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [NTM.Reach] at h
    obtain ⟨e, he, -⟩ := h
    exact absurd he (triv_step acc _ _)

theorem nexp_univ : InNEXP (Set.univ : Set (List Bool)) := by
  refine ⟨trivNTM Set.univ, 0, fun x => ⟨fun t c h => ?_, ?_⟩⟩
  · rw [triv_reach _ x t c h]; exact Nat.zero_le _
  · exact ⟨fun _ => ⟨0, (trivNTM Set.univ).init x, by simp only [NTM.Reach],
      fun c' => triv_step _ _ _, Set.mem_univ _⟩, fun _ => Set.mem_univ _⟩

theorem nexp_empty : InNEXP (∅ : Set (List Bool)) := by
  refine ⟨trivNTM ∅, 0, fun x => ⟨fun t c h => ?_, ?_⟩⟩
  · rw [triv_reach _ x t c h]; exact Nat.zero_le _
  · constructor
    · intro h; exact (h : False).elim
    · rintro ⟨_, _, _, _, h⟩
      exact (h : False).elim

theorem main : Hypothesis → Result := by
  intro H
  refine ⟨fun L hL => ?_, fun L1 L2 h1 h2 => tc0_diff (H _ h1) (H _ h2)⟩
  rw [Set.compl_eq_univ_diff]
  exact tc0_diff (H _ nexp_univ) (H _ hL)

theorem reverse : Result → Hypothesis := by
  intro R L hL
  have := R.2 L ∅ hL nexp_empty
  rwa [Set.diff_empty] at this
