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
/-- A literal: a constant bit, the `i`-th input bit, or its negation
(an out-of-range bit reads as `false`). -/
inductive Lit : Type
  | const (b : Bool) : Lit
  | pos (i : ℕ) : Lit
  | negl (i : ℕ) : Lit

/-- Value of a literal on an input word. -/
def Lit.eval (x : List Bool) : Lit → Bool
  | .const b => b
  | .pos i => x.getD i false
  | .negl i => !(x.getD i false)

/-- Every language obtained from an exponential-time NTM by a non-uniform,
polynomial-length projection (letters are constants, input bits or negated input bits)
is in non-uniform TC0. This contains NEXP with polynomial advice. -/
def Result : Prop :=
  ∀ (M : NTM) (k : ℕ) (len : ℕ → ℕ) (red : ℕ → ℕ → Lit),
    (∀ (x : List Bool) (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c →
        t ≤ 2 ^ (x.length ^ k + k)) →
    (∀ n : ℕ, len n ≤ n ^ k + k) →
    InTC0 {x : List Bool |
      M.Accepts ((List.range (len x.length)).map (fun j => (red x.length j).eval x))}

-- @@ Proof
lemma absorb (B E n : ℕ) (hB : 2 ≤ B) :
    (n + B) ^ E ≤ n ^ (2 * E + (2 * B) ^ E) + (2 * B) ^ E := by
  by_cases h : B ≤ n
  · have h2n : 2 ≤ n := le_trans hB h
    have hm := Nat.mul_le_mul (le_refl n) h2n
    have h1 : n + B ≤ n * n := by omega
    have h2 : (n + B) ^ E ≤ n ^ (2 * E) := by
      calc (n + B) ^ E ≤ (n * n) ^ E := Nat.pow_le_pow_left h1 E
        _ = n ^ (2 * E) := by rw [← pow_two, ← pow_mul]
    have h3 : n ^ (2 * E) ≤ n ^ (2 * E + (2 * B) ^ E) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans h2 (le_trans h3 (Nat.le_add_right _ _))
  · have h1 : (n + B) ^ E ≤ (2 * B) ^ E := Nat.pow_le_pow_left (by omega) E
    exact le_trans h1 (Nat.le_add_left _ _)

lemma size_bound (k c : ℕ) : ∃ c' : ℕ, ∀ n m s : ℕ, m ≤ n ^ k + k → s ≤ m ^ c + c →
    m + s ≤ n ^ c' + c' := by
  refine ⟨2 * ((k + 2) * (c + 1) + 2) + (2 * (k + c + 2)) ^ ((k + 2) * (c + 1) + 2),
    fun n m s hm hs => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = n + (k + c + 2) := ⟨_, rfl⟩
  have hab := absorb (k + c + 2) ((k + 2) * (c + 1) + 2) n (by omega)
  rw [← hQ] at hab
  have hQ2 : 2 ≤ Q := by omega
  have hkQ : k ≤ Q := by omega
  have hcQ : c ≤ Q := by omega
  have a1 : n ^ k ≤ Q ^ k := Nat.pow_le_pow_left (by omega) k
  have a2 : Q ^ k ≤ Q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have a3 : Q ≤ Q ^ (k + 1) := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have a5 : 2 * Q ^ (k + 1) ≤ Q * Q ^ (k + 1) := Nat.mul_le_mul_right _ hQ2
  have a4 : Q ^ (k + 2) = Q * Q ^ (k + 1) := by ring
  have hmP : m ≤ Q ^ (k + 2) := by rw [a4]; omega
  have b1 : m ^ c ≤ Q ^ ((k + 2) * c) := by
    calc m ^ c ≤ (Q ^ (k + 2)) ^ c := Nat.pow_le_pow_left hmP c
      _ = Q ^ ((k + 2) * c) := (pow_mul Q (k + 2) c).symm
  have b2 : Q ^ ((k + 2) * c) ≤ Q ^ ((k + 2) * (c + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  have b3 : Q ^ (k + 2) ≤ Q ^ ((k + 2) * (c + 1)) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have b4 : Q ^ (k + 1) ≤ Q ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have b5 : 4 ≤ Q ^ 2 := by nlinarith
  have b6 : Q ^ ((k + 2) * (c + 1) + 2) = Q ^ 2 * Q ^ ((k + 2) * (c + 1)) := by ring
  have b7 : 4 * Q ^ ((k + 2) * (c + 1)) ≤ Q ^ 2 * Q ^ ((k + 2) * (c + 1)) :=
    Nat.mul_le_mul_right _ b5
  have hsum : m + s ≤ Q ^ ((k + 2) * (c + 1) + 2) := by
    rw [b6]; omega
  exact le_trans hsum (le_trans hab (Nat.add_le_add_left (Nat.le_add_left _ _) _))

/-- Relabel the wires of a gate along an injective map. -/
def Gate.mapE {W W' : Type} (f : W ↪ W') : Gate W → Gate W'
  | .neg w => .neg (f w)
  | .conj S => .conj (S.map f)
  | .disj S => .disj (S.map f)
  | .thr k S => .thr k (S.map f)

lemma Gate.wires_mapE {W W' : Type} (f : W ↪ W') (g : Gate W) :
    (g.mapE f).wires = g.wires.map f := by
  cases g <;> simp [Gate.mapE, Gate.wires]

lemma Gate.holds_mapE {W W' : Type} (f : W ↪ W') (u : W' → Bool) (g : Gate W) :
    (g.mapE f).holds u ↔ g.holds (u ∘ f) := by
  cases g with
  | neg w => exact Iff.rfl
  | conj S =>
    show (∀ w ∈ S.map f, u w = true) ↔ ∀ w ∈ S, (u ∘ f) w = true
    simp
  | disj S =>
    show (∃ w ∈ S.map f, u w = true) ↔ ∃ w ∈ S, (u ∘ f) w = true
    simp
  | thr k S =>
    show k ≤ ((S.map f).filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => (u ∘ f) w = true)).card
    rw [Finset.filter_map, Finset.card_map] <;> rfl

lemma Gate.holds_mapE' {W W' : Type} (f : W ↪ W') (u : W' → Bool) (u' : W → Bool)
    (h : ∀ a, u (f a) = u' a) (g : Gate W) :
    (g.mapE f).holds u ↔ g.holds u' := by
  have e : u ∘ f = u' := funext h
  rw [Gate.holds_mapE, e]

/-- The gate computing a literal. -/
def litGate {n : ℕ} {H : Type} : Lit → Gate (Fin n ⊕ H)
  | .const b => if b then .conj ∅ else .disj ∅
  | .pos i => if h : i < n then .conj {Sum.inl ⟨i, h⟩} else .disj ∅
  | .negl i => if h : i < n then .neg (Sum.inl ⟨i, h⟩) else .conj ∅

lemma getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : ℕ) :
    (List.ofFn x).getD i false = if h : i < n then x ⟨i, h⟩ else false := by
  by_cases h : i < n
  · have hi : i < (List.ofFn x).length := by rw [List.length_ofFn]; exact h
    rw [dif_pos h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp
  · have hi : (List.ofFn x).length ≤ i := by rw [List.length_ofFn]; omega
    rw [dif_neg h, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi] <;> rfl

lemma litGate_holds {n : ℕ} {H : Type} (x : Fin n → Bool) (v : H → Bool) (l : Lit) :
    (litGate l : Gate (Fin n ⊕ H)).holds (Sum.elim x v) ↔ l.eval (List.ofFn x) = true := by
  cases l with
  | const b => cases b <;> simp [litGate, Gate.holds, Lit.eval]
  | pos i =>
    show (litGate (Lit.pos i) : Gate (Fin n ⊕ H)).holds (Sum.elim x v) ↔
      (List.ofFn x).getD i false = true
    rw [getD_ofFn]
    by_cases h : i < n <;> simp [litGate, Gate.holds, h]
  | negl i =>
    show (litGate (Lit.negl i) : Gate (Fin n ⊕ H)).holds (Sum.elim x v) ↔
      (!(List.ofFn x).getD i false) = true
    rw [getD_ofFn]
    by_cases h : i < n <;> simp [litGate, Gate.holds, h]

lemma litGate_wires_inr {n : ℕ} {H : Type} (l : Lit) (j : H) :
    (Sum.inr j : Fin n ⊕ H) ∉ (litGate l : Gate (Fin n ⊕ H)).wires := by
  cases l with
  | const b => cases b <;> simp [litGate, Gate.wires]
  | pos i => by_cases h : i < n <;> simp [litGate, Gate.wires, h]
  | negl i => by_cases h : i < n <;> simp [litGate, Gate.wires, h]

/-- Threshold circuits whose gates are indexed by an arbitrary type. -/
structure GCirc (n : ℕ) (G : Type) where
  gate : G → Gate (Fin n ⊕ G)
  out : G
  level : G → ℕ
  level_lt : ∀ i j : G, Sum.inr j ∈ (gate i).wires → level j < level i

def GCirc.Accepts {n : ℕ} {G : Type} (C : GCirc n G) (x : Fin n → Bool) : Prop :=
  ∃ v : G → Bool, (∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v)) ∧ v C.out = true

def liftW {n : ℕ} {α β : Type} (f : α ↪ β) : (Fin n ⊕ α) ↪ (Fin n ⊕ β) :=
  Function.Embedding.sumMap (Function.Embedding.refl _) f

lemma liftW_inl {n : ℕ} {α β : Type} (f : α ↪ β) (i : Fin n) :
    liftW f (Sum.inl i : Fin n ⊕ α) = Sum.inl i := rfl

lemma liftW_inr {n : ℕ} {α β : Type} (f : α ↪ β) (a : α) :
    liftW (n := n) f (Sum.inr a) = Sum.inr (f a) := rfl

def GCirc.toThr {n : ℕ} {G : Type} [Fintype G] (C : GCirc n G) : ThrCircuit n where
  size := Fintype.card G
  gate i := (C.gate ((Fintype.equivFin G).symm i)).mapE
    (liftW (Fintype.equivFin G).toEmbedding)
  out := Fintype.equivFin G C.out
  level i := C.level ((Fintype.equivFin G).symm i)
  level_lt := by
    intro i j hj
    have hj' : Sum.inr j ∈ ((C.gate ((Fintype.equivFin G).symm i)).mapE
        (liftW (n := n) (Fintype.equivFin G).toEmbedding)).wires := hj
    rw [Gate.wires_mapE, Finset.mem_map] at hj'
    obtain ⟨a, ha, hae⟩ := hj'
    cases a with
    | inl a =>
      rw [liftW_inl] at hae
      exact absurd hae Sum.inl_ne_inr
    | inr a =>
      rw [liftW_inr] at hae
      have h2 : (Fintype.equivFin G) a = j := Sum.inr_injective hae
      show C.level ((Fintype.equivFin G).symm j) < C.level ((Fintype.equivFin G).symm i)
      rw [← h2, Equiv.symm_apply_apply]
      exact C.level_lt _ _ ha

lemma GCirc.toThr_accepts {n : ℕ} {G : Type} [Fintype G] (C : GCirc n G)
    (x : Fin n → Bool) : C.toThr.Accepts x ↔ C.Accepts x := by
  constructor
  · rintro ⟨v, hv, hout⟩
    refine ⟨fun g => v (Fintype.equivFin G g), fun g => ?_, hout⟩
    have h3 := hv (Fintype.equivFin G g)
    have e : C.toThr.gate (Fintype.equivFin G g) =
        (C.gate g).mapE (liftW (n := n) (Fintype.equivFin G).toEmbedding) := by
      show (C.gate ((Fintype.equivFin G).symm (Fintype.equivFin G g))).mapE _ = _
      rw [Equiv.symm_apply_apply]
    rw [e] at h3
    refine h3.trans (Gate.holds_mapE' _ _ _ ?_ _)
    intro a
    cases a <;> rfl
  · rintro ⟨v, hv, hout⟩
    refine ⟨fun i => v ((Fintype.equivFin G).symm i), fun i => ?_, ?_⟩
    · have h2 := Gate.holds_mapE (liftW (n := n) (Fintype.equivFin G).toEmbedding)
        (Sum.elim x (fun i => v ((Fintype.equivFin G).symm i)))
        (C.gate ((Fintype.equivFin G).symm i))
      have hfun : (Sum.elim x (fun i => v ((Fintype.equivFin G).symm i)) ∘
          ⇑(liftW (n := n) (Fintype.equivFin G).toEmbedding)) = Sum.elim x v := by
        funext a
        cases a with
        | inl a => rfl
        | inr a =>
          show v ((Fintype.equivFin G).symm ((Fintype.equivFin G) a)) = v a
          rw [Equiv.symm_apply_apply]
      rw [hfun] at h2
      exact (hv _).trans h2.symm
    · show v ((Fintype.equivFin G).symm (Fintype.equivFin G C.out)) = true
      rw [Equiv.symm_apply_apply]
      exact hout

/-- Precompose a circuit with a projection: one copy gate per letter, then the old
circuit one level higher. -/
def compose {n m : ℕ} (C : ThrCircuit m) (lits : Fin m → Lit) :
    GCirc n (Fin m ⊕ Fin C.size) where
  gate := Sum.elim (fun j => litGate (lits j))
    (fun g => (C.gate g).mapE Function.Embedding.inr)
  out := Sum.inr C.out
  level := Sum.elim (fun _ => 0) (fun g => C.level g + 1)
  level_lt := by
    intro i j hj
    cases i with
    | inl a => exact absurd hj (litGate_wires_inr (lits a) j)
    | inr g =>
      have hj' : Sum.inr j ∈ ((C.gate g).mapE (Function.Embedding.inr :
          (Fin m ⊕ Fin C.size) ↪ (Fin n ⊕ (Fin m ⊕ Fin C.size)))).wires := hj
      rw [Gate.wires_mapE, Finset.mem_map] at hj'
      obtain ⟨a, ha, hae⟩ := hj'
      have haj : a = j := Sum.inr_injective hae
      subst haj
      cases a with
      | inl j' => show 0 < C.level g + 1; omega
      | inr g' =>
        show C.level g' + 1 < C.level g + 1
        have := C.level_lt g g' ha
        omega

lemma compose_accepts {n m : ℕ} (C : ThrCircuit m) (lits : Fin m → Lit)
    (x : Fin n → Bool) :
    (compose (n := n) C lits).Accepts x ↔
      C.Accepts (fun j => (lits j).eval (List.ofFn x)) := by
  constructor
  · rintro ⟨v, hv, hout⟩
    have hy : ∀ j, v (Sum.inl j) = (lits j).eval (List.ofFn x) := by
      intro j
      have h1 : v (Sum.inl j) = true ↔
          (litGate (lits j) : Gate (Fin n ⊕ (Fin m ⊕ Fin C.size))).holds (Sum.elim x v) :=
        hv (Sum.inl j)
      rw [litGate_holds] at h1
      exact Bool.eq_iff_iff.mpr h1
    refine ⟨fun g => v (Sum.inr g), fun g => ?_, hout⟩
    have h1 : v (Sum.inr g) = true ↔ ((C.gate g).mapE (Function.Embedding.inr :
        (Fin m ⊕ Fin C.size) ↪ (Fin n ⊕ (Fin m ⊕ Fin C.size)))).holds (Sum.elim x v) :=
      hv (Sum.inr g)
    rw [Gate.holds_mapE] at h1
    have hfun : (Sum.elim x v ∘ ⇑(Function.Embedding.inr :
        (Fin m ⊕ Fin C.size) ↪ (Fin n ⊕ (Fin m ⊕ Fin C.size)))) =
        Sum.elim (fun j => (lits j).eval (List.ofFn x)) (fun g => v (Sum.inr g)) := by
      funext a
      cases a with
      | inl j => exact hy j
      | inr g => rfl
    rw [hfun] at h1
    exact h1
  · rintro ⟨w, hw, hout⟩
    refine ⟨Sum.elim (fun j => (lits j).eval (List.ofFn x)) w, ?_, hout⟩
    intro i
    cases i with
    | inl j =>
      exact (litGate_holds x (Sum.elim (fun j => (lits j).eval (List.ofFn x)) w)
        (lits j)).symm
    | inr g =>
      have h2 := Gate.holds_mapE (Function.Embedding.inr :
          (Fin m ⊕ Fin C.size) ↪ (Fin n ⊕ (Fin m ⊕ Fin C.size)))
        (Sum.elim x (Sum.elim (fun j => (lits j).eval (List.ofFn x)) w)) (C.gate g)
      exact (hw g).trans h2.symm

lemma ofFn_eq_range_map (m : ℕ) (f : ℕ → Bool) :
    List.ofFn (fun j : Fin m => f j) = (List.range m).map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem main : Hypothesis → Result := by
  intro hyp M k len red hM hlen
  obtain ⟨d, c, hC⟩ := hyp {y | M.Accepts y} ⟨M, k, fun x => ⟨hM x, Iff.rfl⟩⟩
  obtain ⟨c', hc'⟩ := size_bound k c
  refine ⟨d + 1, c', fun n => ?_⟩
  obtain ⟨C, hsize, hdepth, hacc⟩ := hC (len n)
  have hcl : ∀ g, (compose (n := n) C (fun j => red n j)).level g < d + 1 := by
    intro g
    cases g with
    | inl j => show 0 < d + 1; omega
    | inr g =>
      show C.level g + 1 < d + 1
      have := hdepth g
      omega
  refine ⟨(compose (n := n) C (fun j => red n j)).toThr, ?_, ?_, ?_⟩
  · show Fintype.card (Fin (len n) ⊕ Fin C.size) ≤ n ^ c' + c'
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact hc' n (len n) C.size (hlen n) hsize
  · intro i
    exact hcl _
  · intro x
    rw [GCirc.toThr_accepts, compose_accepts, hacc]
    have e1 : (List.range (len (List.ofFn x).length)).map
        (fun j => (red (List.ofFn x).length j).eval (List.ofFn x)) =
        List.ofFn (fun j : Fin (len n) => (red n j).eval (List.ofFn x)) := by
      rw [List.length_ofFn]
      exact (ofFn_eq_range_map _ _).symm
    exact Iff.of_eq (congrArg M.Accepts e1.symm)

lemma exp_mono (n k : ℕ) : n ^ k + k ≤ n ^ (k + 1) + (k + 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · rw [zero_pow (by omega : k ≠ 0)]; omega
  · have := Nat.pow_le_pow_right h (by omega : k ≤ k + 1)
    omega

lemma le_n (n k : ℕ) : n ≤ n ^ (k + 1) + (k + 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · omega
  · have := Nat.pow_le_pow_right h (show 1 ≤ k + 1 by omega)
    rw [pow_one] at this
    omega

lemma map_getD_range (y : List Bool) :
    (List.range y.length).map (fun j => (Lit.pos j).eval y) = y := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    show y.getD i false = y[i]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] <;> rfl

theorem reverse : Result → Hypothesis := by
  rintro hR L ⟨M, k, hM⟩
  have hb : ∀ (x : List Bool) (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c →
      t ≤ 2 ^ (x.length ^ (k + 1) + (k + 1)) := by
    intro x t c hr
    exact le_trans ((hM x).1 t c hr)
      (Nat.pow_le_pow_right (by norm_num) (exp_mono x.length k))
  obtain ⟨d, c, hC⟩ :=
    hR M (k + 1) (fun n => n) (fun _ j => Lit.pos j) hb (fun n => le_n n k)
  refine ⟨d, c, fun n => ?_⟩
  obtain ⟨C, h1, h2, h3⟩ := hC n
  refine ⟨C, h1, h2, fun x => ?_⟩
  rw [h3]
  exact (Iff.of_eq (congrArg M.Accepts (map_getD_range (List.ofFn x)))).trans
    (hM (List.ofFn x)).2.symm
