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
  ∀ L₁ L₂ : Set (List Bool), InNEXP L₁ → InNEXP L₂ → InTC0 (L₁ \ L₂)

-- @@ Proof
lemma Gate.holds_congr {W : Type} (g : Gate W) (u u' : W → Bool)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    simp only [Gate.holds]
    rw [h w (by simp [Gate.wires])]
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
    simp only [Gate.holds]
    have hS : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) :=
      Finset.filter_congr (fun w hw => by rw [h w hw])
    rw [hS]

def Gate.map {W W' : Type} (f : W ↪ W') : Gate W → Gate W'
  | .neg w => .neg (f w)
  | .conj S => .conj (S.map f)
  | .disj S => .disj (S.map f)
  | .thr k S => .thr k (S.map f)

lemma Gate.wires_map {W W' : Type} (f : W ↪ W') (g : Gate W) :
    (g.map f).wires = g.wires.map f := by
  cases g <;> simp [Gate.map, Gate.wires]

lemma Gate.holds_map {W W' : Type} (f : W ↪ W') (u : W' → Bool) (g : Gate W) :
    (g.map f).holds u ↔ g.holds (u ∘ f) := by
  cases g with
  | neg w => exact Iff.rfl
  | conj S => simp [Gate.map, Gate.holds]
  | disj S => simp [Gate.map, Gate.holds]
  | thr k S =>
    simp only [Gate.map, Gate.holds, Finset.filter_map, Finset.card_map]
    exact Iff.rfl

structure GCirc (n : ℕ) (α : Type) where
  gate : α → Gate (Fin n ⊕ α)
  out : α
  level : α → ℕ
  level_lt : ∀ i j : α, Sum.inr j ∈ (gate i).wires → level j < level i

def GCirc.Acc {n : ℕ} {α : Type} (C : GCirc n α) (x : Fin n → Bool) : Prop :=
  ∃ v : α → Bool, (∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)) ∧ v C.out = true

def GCirc.step {n : ℕ} {α : Type} (C : GCirc n α) (x : Fin n → Bool) (v : α → Bool)
    (i : α) : Bool :=
  @decide ((C.gate i).holds (Sum.elim x v)) (Classical.dec _)

lemma GCirc.step_true {n : ℕ} {α : Type} (C : GCirc n α) (x : Fin n → Bool)
    (v : α → Bool) (i : α) :
    C.step x v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  unfold GCirc.step
  exact @decide_eq_true_iff _ (Classical.dec _)

lemma GCirc.step_congr {n : ℕ} {α : Type} (C : GCirc n α) (x : Fin n → Bool)
    (v v' : α → Bool) (i : α)
    (h : ∀ j, Sum.inr j ∈ (C.gate i).wires → v j = v' j) :
    C.step x v i = C.step x v' i := by
  rw [Bool.eq_iff_iff, C.step_true, C.step_true]
  apply Gate.holds_congr
  intro w hw
  rcases w with a | j
  · rfl
  · exact h j hw

def GCirc.iter {n : ℕ} {α : Type} (C : GCirc n α) (x : Fin n → Bool) : ℕ → α → Bool
  | 0 => fun _ => false
  | t + 1 => C.step x (C.iter x t)

lemma GCirc.iter_stable {n : ℕ} {α : Type} (C : GCirc n α) (x : Fin n → Bool) :
    ∀ t i, C.level i < t → C.iter x t i = C.iter x (t + 1) i := by
  intro t
  induction t with
  | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
  | succ t ih =>
    intro i hi
    show C.step x (C.iter x t) i = C.step x (C.iter x (t + 1)) i
    apply C.step_congr
    intro j hj
    have := C.level_lt i j hj
    exact ih j (by omega)

lemma GCirc.cons_eq_iter {n : ℕ} {α : Type} (C : GCirc n α) (x : Fin n → Bool)
    (v : α → Bool) (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)) :
    ∀ t i, C.level i < t → v i = C.iter x t i := by
  intro t
  induction t with
  | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
  | succ t ih =>
    intro i hi
    have e1 : v i = C.step x v i := by
      rw [Bool.eq_iff_iff, hv i, C.step_true]
    rw [e1]
    show C.step x v i = C.step x (C.iter x t) i
    apply C.step_congr
    intro j hj
    have := C.level_lt i j hj
    exact ih j (by omega)

def GCirc.depthBound {n : ℕ} {α : Type} [Fintype α] (C : GCirc n α) : ℕ :=
  Finset.univ.sup C.level + 1

lemma GCirc.level_lt_bound {n : ℕ} {α : Type} [Fintype α] (C : GCirc n α) (i : α) :
    C.level i < C.depthBound :=
  Nat.lt_succ_of_le (Finset.le_sup (f := C.level) (Finset.mem_univ i))

def GCirc.eval {n : ℕ} {α : Type} [Fintype α] (C : GCirc n α) (x : Fin n → Bool) :
    α → Bool :=
  C.iter x C.depthBound

lemma GCirc.eval_cons {n : ℕ} {α : Type} [Fintype α] (C : GCirc n α) (x : Fin n → Bool) :
    ∀ i, C.eval x i = true ↔ (C.gate i).holds (Sum.elim x (C.eval x)) := by
  intro i
  unfold GCirc.eval
  rw [C.iter_stable x C.depthBound i (C.level_lt_bound i)]
  exact C.step_true x (C.iter x C.depthBound) i

lemma GCirc.cons_eq_eval {n : ℕ} {α : Type} [Fintype α] (C : GCirc n α)
    (x : Fin n → Bool) (v : α → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)) : v = C.eval x :=
  funext fun i => C.cons_eq_iter x v hv _ i (C.level_lt_bound i)

def ThrCircuit.toG {n : ℕ} (C : ThrCircuit n) : GCirc n (Fin C.size) :=
  ⟨C.gate, C.out, C.level, C.level_lt⟩

def sumEmb (n : ℕ) {α : Type} {m : ℕ} (e : α ≃ Fin m) : Fin n ⊕ α ↪ Fin n ⊕ Fin m :=
  ⟨Sum.map id e, by
    intro a b h
    rcases a with a | a <;> rcases b with b | b <;> simp at h <;> simp [h]⟩

lemma sumEmb_apply (n : ℕ) {α : Type} {m : ℕ} (e : α ≃ Fin m) (s : Fin n ⊕ α) :
    sumEmb n e s = Sum.map id e s := rfl

lemma elim_comp_sumEmb {n : ℕ} {α : Type} {m : ℕ} (e : α ≃ Fin m) (x : Fin n → Bool)
    (v : Fin m → Bool) : Sum.elim x v ∘ ⇑(sumEmb n e) = Sum.elim x (v ∘ e) := by
  funext s; cases s <;> rfl

def GCirc.toThr {n : ℕ} {α : Type} (C : GCirc n α) {m : ℕ} (e : α ≃ Fin m) :
    ThrCircuit n where
  size := m
  gate i := (C.gate (e.symm i)).map (sumEmb n e)
  out := e C.out
  level i := C.level (e.symm i)
  level_lt := by
    intro i j h
    show C.level (e.symm j) < C.level (e.symm i)
    simp only [Gate.wires_map, Finset.mem_map] at h
    obtain ⟨a, ha, hEq⟩ := h
    rcases a with b | k
    · simp [sumEmb_apply] at hEq
    · obtain rfl : e k = j := by simpa [sumEmb_apply] using hEq
      simpa using C.level_lt _ _ ha

lemma GCirc.toThr_accepts {n : ℕ} {α : Type} (C : GCirc n α) {m : ℕ} (e : α ≃ Fin m)
    (x : Fin n → Bool) : (C.toThr e).Accepts x ↔ C.Acc x := by
  show (∃ v : Fin m → Bool,
      (∀ i, v i = true ↔ ((C.gate (e.symm i)).map (sumEmb n e)).holds (Sum.elim x v)) ∧
        v (e C.out) = true) ↔ C.Acc x
  constructor
  · rintro ⟨v, hv, ho⟩
    refine ⟨v ∘ e, fun i => ?_, ho⟩
    have h := hv (e i)
    rw [Gate.holds_map, elim_comp_sumEmb, Equiv.symm_apply_apply] at h
    exact h
  · rintro ⟨w, hw, ho⟩
    refine ⟨w ∘ e.symm, fun i => ?_, ?_⟩
    · rw [Gate.holds_map, elim_comp_sumEmb]
      have hc : (w ∘ e.symm) ∘ e = w := by funext a; simp
      rw [hc]
      exact hw _
    · show w (e.symm (e C.out)) = true
      rw [Equiv.symm_apply_apply]; exact ho

abbrev DA (s1 s2 : ℕ) : Type := Fin s1 ⊕ (Fin s2 ⊕ Bool)

def emb1 (n s1 s2 : ℕ) : Fin n ⊕ Fin s1 ↪ Fin n ⊕ DA s1 s2 :=
  ⟨Sum.map id Sum.inl, by
    intro a b h
    rcases a with a | a <;> rcases b with b | b <;> simp at h <;> simp [h]⟩

def emb2 (n s1 s2 : ℕ) : Fin n ⊕ Fin s2 ↪ Fin n ⊕ DA s1 s2 :=
  ⟨Sum.map id (fun j => Sum.inr (Sum.inl j)), by
    intro a b h
    rcases a with a | a <;> rcases b with b | b <;> simp at h <;> simp [h]⟩

lemma emb1_apply (n s1 s2 : ℕ) (s : Fin n ⊕ Fin s1) :
    emb1 n s1 s2 s = Sum.map id Sum.inl s := rfl

lemma emb2_apply (n s1 s2 : ℕ) (s : Fin n ⊕ Fin s2) :
    emb2 n s1 s2 s = Sum.map id (fun j => (Sum.inr (Sum.inl j) : DA s1 s2)) s := rfl

lemma elim_emb1 {n s1 s2 : ℕ} (x : Fin n → Bool) (v : DA s1 s2 → Bool) :
    Sum.elim x v ∘ ⇑(emb1 n s1 s2) = Sum.elim x (fun i => v (Sum.inl i)) := by
  funext s; cases s <;> rfl

lemma elim_emb2 {n s1 s2 : ℕ} (x : Fin n → Bool) (v : DA s1 s2 → Bool) :
    Sum.elim x v ∘ ⇑(emb2 n s1 s2) = Sum.elim x (fun j => v (Sum.inr (Sum.inl j))) := by
  funext s; cases s <;> rfl

def diffGate {n : ℕ} (C1 C2 : ThrCircuit n) :
    DA C1.size C2.size → Gate (Fin n ⊕ DA C1.size C2.size)
  | Sum.inl i => (C1.gate i).map (emb1 n C1.size C2.size)
  | Sum.inr (Sum.inl j) => (C2.gate j).map (emb2 n C1.size C2.size)
  | Sum.inr (Sum.inr false) => .neg (Sum.inr (Sum.inr (Sum.inl C2.out)))
  | Sum.inr (Sum.inr true) =>
      .conj {Sum.inr (Sum.inl C1.out), Sum.inr (Sum.inr (Sum.inr false))}

def diffLevel {n : ℕ} (C1 C2 : ThrCircuit n) : DA C1.size C2.size → ℕ
  | Sum.inl i => C1.level i
  | Sum.inr (Sum.inl j) => C2.level j
  | Sum.inr (Sum.inr false) => C2.level C2.out + 1
  | Sum.inr (Sum.inr true) => C1.level C1.out + C2.level C2.out + 2

def diffG {n : ℕ} (C1 C2 : ThrCircuit n) : GCirc n (DA C1.size C2.size) where
  gate := diffGate C1 C2
  out := Sum.inr (Sum.inr true)
  level := diffLevel C1 C2
  level_lt := by
    intro i j h
    rcases i with i | i | b
    · simp only [diffGate, Gate.wires_map, Finset.mem_map] at h
      obtain ⟨a, ha, hEq⟩ := h
      rcases a with a | k
      · simp [emb1_apply] at hEq
      · obtain rfl : (Sum.inl k : DA C1.size C2.size) = j := by
          simpa [emb1_apply] using hEq
        simp only [diffLevel]
        exact C1.level_lt i k ha
    · simp only [diffGate, Gate.wires_map, Finset.mem_map] at h
      obtain ⟨a, ha, hEq⟩ := h
      rcases a with a | k
      · simp [emb2_apply] at hEq
      · obtain rfl : (Sum.inr (Sum.inl k) : DA C1.size C2.size) = j := by
          simpa [emb2_apply] using hEq
        simp only [diffLevel]
        exact C2.level_lt i k ha
    · cases b
      · simp [diffGate, Gate.wires] at h
        subst h
        simp only [diffLevel] <;> omega
      · simp [diffGate, Gate.wires] at h
        rcases h with h | h <;> subst h <;> simp only [diffLevel] <;> omega

lemma diffG_gate {n : ℕ} (C1 C2 : ThrCircuit n) (a : DA C1.size C2.size) :
    (diffG C1 C2).gate a = diffGate C1 C2 a := rfl

lemma diffG_level {n : ℕ} (C1 C2 : ThrCircuit n) (a : DA C1.size C2.size) :
    (diffG C1 C2).level a = diffLevel C1 C2 a := rfl

def diffVal {s1 s2 : ℕ} (v1 : Fin s1 → Bool) (v2 : Fin s2 → Bool) (o1 : Fin s1)
    (o2 : Fin s2) : DA s1 s2 → Bool
  | Sum.inl i => v1 i
  | Sum.inr (Sum.inl j) => v2 j
  | Sum.inr (Sum.inr false) => !(v2 o2)
  | Sum.inr (Sum.inr true) => v1 o1 && !(v2 o2)

lemma diffG_acc {n : ℕ} (C1 C2 : ThrCircuit n) (x : Fin n → Bool) :
    (diffG C1 C2).Acc x ↔ C1.Accepts x ∧ ¬ C2.Accepts x := by
  constructor
  · rintro ⟨v, hv, ho⟩
    have hA := (hv (Sum.inr (Sum.inr true))).1 ho
    simp only [diffG_gate, diffGate, Gate.holds] at hA
    have hA1 : v (Sum.inl C1.out) = true := hA (Sum.inr (Sum.inl C1.out)) (by simp)
    have hA2 : v (Sum.inr (Sum.inr false)) = true :=
      hA (Sum.inr (Sum.inr (Sum.inr false))) (by simp)
    have hN := (hv (Sum.inr (Sum.inr false))).1 hA2
    simp only [diffG_gate, diffGate, Gate.holds] at hN
    have hN' : v (Sum.inr (Sum.inl C2.out)) = false := hN
    have hv1 : ∀ i, (fun i => v (Sum.inl i)) i = true ↔
        (C1.gate i).holds (Sum.elim x (fun i => v (Sum.inl i))) := by
      intro i
      have h := hv (Sum.inl i)
      simp only [diffG_gate, diffGate, Gate.holds_map, elim_emb1] at h
      exact h
    have hv2 : ∀ j, (fun j => v (Sum.inr (Sum.inl j))) j = true ↔
        (C2.gate j).holds (Sum.elim x (fun j => v (Sum.inr (Sum.inl j)))) := by
      intro j
      have h := hv (Sum.inr (Sum.inl j))
      simp only [diffG_gate, diffGate, Gate.holds_map, elim_emb2] at h
      exact h
    refine ⟨⟨fun i => v (Sum.inl i), hv1, hA1⟩, ?_⟩
    rintro ⟨w, hw, hwo⟩
    have e1 := C2.toG.cons_eq_eval x w hw
    have e2 := C2.toG.cons_eq_eval x (fun j => v (Sum.inr (Sum.inl j))) hv2
    have h3 : w C2.out = v (Sum.inr (Sum.inl C2.out)) := congrFun (e1.trans e2.symm) C2.out
    rw [h3, hN'] at hwo
    simp at hwo
  · rintro ⟨⟨v1, hv1, ho1⟩, h2⟩
    obtain ⟨v2, hv2⟩ : ∃ v2 : Fin C2.size → Bool,
        ∀ j, v2 j = true ↔ (C2.gate j).holds (Sum.elim x v2) :=
      ⟨C2.toG.eval x, C2.toG.eval_cons x⟩
    have ho2 : v2 C2.out = false := by
      cases h : v2 C2.out
      · rfl
      · exact (h2 ⟨v2, hv2, h⟩).elim
    refine ⟨diffVal v1 v2 C1.out C2.out, ?_, ?_⟩
    · intro i
      rcases i with i | j | b
      · simp only [diffG_gate, diffGate, Gate.holds_map, elim_emb1, diffVal]
        exact hv1 i
      · simp only [diffG_gate, diffGate, Gate.holds_map, elim_emb2, diffVal]
        exact hv2 j
      · cases b
        · simp [diffG_gate, diffGate, Gate.holds, diffVal]
        · simp [diffG_gate, diffGate, Gate.holds, diffVal]
    · show diffVal v1 v2 C1.out C2.out (Sum.inr (Sum.inr true)) = true
      simp [diffVal, ho1, ho2]

lemma diffG_level_bound {n : ℕ} (C1 C2 : ThrCircuit n) {d1 d2 : ℕ}
    (h1 : ∀ i, C1.level i < d1) (h2 : ∀ i, C2.level i < d2) (a : DA C1.size C2.size) :
    (diffG C1 C2).level a < d1 + d2 + 1 := by
  have o1 := h1 C1.out
  have o2 := h2 C2.out
  rw [diffG_level]
  rcases a with a | a | b
  · have := h1 a; simp only [diffLevel]; omega
  · have := h2 a; simp only [diffLevel]; omega
  · cases b <;> simp only [diffLevel] <;> omega

lemma pow_add_pow_le (n a b : ℕ) : n ^ a + n ^ b ≤ n ^ (a + b + 4) + 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have ha : (0:ℕ) ^ a ≤ 1 := by rcases a with _ | a <;> simp
      have hb : (0:ℕ) ^ b ≤ 1 := by rcases b with _ | b <;> simp
      have hc : (0:ℕ) ^ (a + b + 4) = 0 := by simp
      omega
    · norm_num
  · have h1 : n ^ a ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : n ^ b ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n ^ (a + b + 1) ≤ n ^ (a + b + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : n ^ (a + b + 1) = n ^ (a + b) * n := pow_succ n (a + b)
    have h6 : n ^ (a + b) * 2 ≤ n ^ (a + b + 1) := by
      rw [h4]; exact Nat.mul_le_mul le_rfl hn
    omega

theorem main : Hypothesis → Result := by
  intro H L1 L2 h1 h2
  obtain ⟨d1, c1, hC1⟩ := H L1 h1
  obtain ⟨d2, c2, hC2⟩ := H L2 h2
  refine ⟨d1 + d2 + 1, c1 + c2 + 4, fun n => ?_⟩
  obtain ⟨C1, hs1, hl1, ha1⟩ := hC1 n
  obtain ⟨C2, hs2, hl2, ha2⟩ := hC2 n
  refine ⟨(diffG C1 C2).toThr (Fintype.equivFin (DA C1.size C2.size)), ?_, ?_, ?_⟩
  · show Fintype.card (DA C1.size C2.size) ≤ n ^ (c1 + c2 + 4) + (c1 + c2 + 4)
    have hcard : Fintype.card (DA C1.size C2.size) = C1.size + (C2.size + 2) := by
      simp [DA]
    have hp := pow_add_pow_le n c1 c2
    omega
  · intro i
    exact diffG_level_bound C1 C2 hl1 hl2 ((Fintype.equivFin (DA C1.size C2.size)).symm i)
  · intro x
    rw [GCirc.toThr_accepts, diffG_acc, ha1, ha2]
    exact (Set.mem_sdiff _).symm

lemma empty_in_NEXP : InNEXP (∅ : Set (List Bool)) := by
  refine ⟨{ states := 1, extra := 0, start := 0, accepting := ∅, trans := fun _ _ => ∅ },
    0, fun x => ⟨?_, ?_⟩⟩
  · intro t c h
    cases t with
    | zero => exact Nat.zero_le _
    | succ t => simp [NTM.Reach, NTM.Step] at h
  · constructor
    · intro hx; simp at hx
    · rintro ⟨t, c, _, _, hc⟩
      simp at hc

theorem reverse : Result → Hypothesis := by
  intro R L hL
  have h := R L ∅ hL empty_in_NEXP
  rwa [Set.sdiff_empty] at h
