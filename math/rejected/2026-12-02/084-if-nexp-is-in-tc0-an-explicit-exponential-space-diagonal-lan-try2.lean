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
/-- `A` is computed by a threshold circuit (any depth) with at most `s` gates. -/
def SmallThr (n s : ℕ) (A : Set (Fin n → Bool)) : Prop :=
  ∃ C : ThrCircuit n, C.size ≤ s ∧ ∀ x : Fin n → Bool, C.Accepts x ↔ x ∈ A

/-- Quasi-polynomial size bound `2^((log n)^2)`. -/
def hardBound (n : ℕ) : ℕ := 2 ^ (Nat.log 2 n ^ 2)

/-- Sets as predicates. -/
def setPropEquiv (α : Type) : Set α ≃ (α → Prop) where
  toFun := fun A x => x ∈ A
  invFun := fun p => {x | p x}
  left_inv := by intro A; ext x; simp
  right_inv := by intro p; funext x; simp

/-- Standard binary encoding of truth tables on `n` bits. -/
def ttEquiv (n : ℕ) : Set (Fin n → Bool) ≃ Fin (2 ^ (2 ^ n)) :=
  (setPropEquiv (Fin n → Bool)).trans
    ((Equiv.arrowCongr
      ((Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv)
      (Equiv.propEquivBool.trans finTwoEquiv.symm)).trans finFunctionFinEquiv)

/-- The first truth table (in the binary enumeration) with no threshold circuit
of size at most `hardBound n`. -/
def HardSlice (n : ℕ) : Set (Fin n → Bool) :=
  {x | ∃ t : Fin (2 ^ (2 ^ n)),
    ¬ SmallThr n (hardBound n) ((ttEquiv n).symm t) ∧
    (∀ t' : Fin (2 ^ (2 ^ n)), t' < t → SmallThr n (hardBound n) ((ttEquiv n).symm t')) ∧
    x ∈ (ttEquiv n).symm t}

/-- The diagonal language: its length-`n` slice is `HardSlice n`. -/
def HardLang : Set (List Bool) :=
  {w | ∃ (n : ℕ) (x : Fin n → Bool), List.ofFn x = w ∧ x ∈ HardSlice n}

def Result : Prop := ¬ InNEXP HardLang

-- @@ Proof
abbrev GateCode (W : Type) [Fintype W] : Type :=
  (Bool × Bool) × Fin (Fintype.card W + 2) × Finset W

def gateCode {W : Type} [Fintype W] : Gate W → GateCode W
  | .neg w => ((false, false), ⟨0, by omega⟩, {w})
  | .conj S => ((false, true), ⟨0, by omega⟩, S)
  | .disj S => ((true, false), ⟨0, by omega⟩, S)
  | .thr k S => ((true, true),
      ⟨min k (S.card + 1), by have := Finset.card_le_univ S; omega⟩, S)

theorem gateCode_holds {W : Type} [Fintype W] (g g' : Gate W)
    (h : gateCode g = gateCode g') (u : W → Bool) : g.holds u ↔ g'.holds u := by
  rcases g with w | S | S | ⟨k, S⟩ <;> rcases g' with w' | S' | S' | ⟨k', S'⟩ <;>
    simp [gateCode] at h
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨hk, hS⟩ := h; subst hS; simp only [Gate.holds];
       have hc := Finset.card_filter_le ‹Finset W› (fun w => u w = true);
       constructor <;> intro hh <;> omega)

def accSet {n s : ℕ} (g : Fin s → Gate (Fin n ⊕ Fin s)) (o : Fin s) :
    Set (Fin n → Bool) :=
  {x | ∃ v : Fin s → Bool, (∀ i, v i = true ↔ (g i).holds (Sum.elim x v)) ∧ v o = true}

theorem accSet_congr {n s : ℕ} (g g' : Fin s → Gate (Fin n ⊕ Fin s))
    (h : ∀ i u, (g i).holds u ↔ (g' i).holds u) (o : Fin s) :
    accSet g o = accSet g' o := by
  ext x
  simp only [accSet, Set.mem_setOf_eq, h]

open Classical in
def codeSet (n s : ℕ) (e : Fin s → GateCode (Fin n ⊕ Fin s)) (o : Fin s) :
    Set (Fin n → Bool) :=
  if h : ∃ g : Fin s → Gate (Fin n ⊕ Fin s), (fun i => gateCode (g i)) = e
  then accSet (Classical.choose h) o else ∅

theorem codeSet_spec {n s : ℕ} (g : Fin s → Gate (Fin n ⊕ Fin s)) (o : Fin s) :
    codeSet n s (fun i => gateCode (g i)) o = accSet g o := by
  have h : ∃ g' : Fin s → Gate (Fin n ⊕ Fin s),
      (fun i => gateCode (g' i)) = (fun i => gateCode (g i)) := ⟨g, rfl⟩
  unfold codeSet
  rw [dif_pos h]
  apply accSet_congr
  intro i u
  exact gateCode_holds (Classical.choose h i) (g i)
    (congrFun (Classical.choose_spec h) i) u

abbrev CircCode (n s : ℕ) : Type :=
  Σ m : Fin (s + 1), (Fin m.val → GateCode (Fin n ⊕ Fin m.val)) × Fin m.val

def decodeSet (n s : ℕ) (p : CircCode n s) : Set (Fin n → Bool) :=
  codeSet n p.1.val p.2.1 p.2.2

theorem wild_lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem card_fiber_le (n s m : ℕ) (hm : m ≤ s) :
    Fintype.card ((Fin m → GateCode (Fin n ⊕ Fin m)) × Fin m)
      ≤ 2 ^ ((2 * (n + s) + 4) * s) * s := by
  have hcard : Fintype.card ((Fin m → GateCode (Fin n ⊕ Fin m)) × Fin m)
      = (4 * (n + m + 2) * 2 ^ (n + m)) ^ m * m := by
    simp only [GateCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_finset, Fintype.card_sum] <;> ring
  rw [hcard]
  have hX : 4 * (n + m + 2) * 2 ^ (n + m) ≤ 2 ^ (2 * (n + s) + 4) := by
    calc 4 * (n + m + 2) * 2 ^ (n + m) ≤ 4 * 2 ^ (n + m + 2) * 2 ^ (n + m) :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl (le_of_lt (wild_lt_two_pow _))) le_rfl
      _ = 2 ^ (2 * (n + m) + 4) := by ring
      _ ≤ 2 ^ (2 * (n + s) + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (4 * (n + m + 2) * 2 ^ (n + m)) ^ m * m ≤ (2 ^ (2 * (n + s) + 4)) ^ m * s :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hX m) hm
    _ ≤ (2 ^ (2 * (n + s) + 4)) ^ s * s :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hm) le_rfl
    _ = 2 ^ ((2 * (n + s) + 4) * s) * s := by rw [← pow_mul]

theorem card_codes_le (n s : ℕ) :
    Fintype.card (CircCode n s) ≤ 2 ^ ((2 * (n + s) + 4) * s + 2 * s) := by
  rw [Fintype.card_sigma]
  calc _ ≤ ∑ _a : Fin (s + 1), 2 ^ ((2 * (n + s) + 4) * s) * s :=
        Finset.sum_le_sum (fun a _ => card_fiber_le n s a.val (Nat.lt_succ_iff.mp a.isLt))
    _ = (s + 1) * (2 ^ ((2 * (n + s) + 4) * s) * s) := by simp
    _ ≤ 2 ^ s * (2 ^ ((2 * (n + s) + 4) * s) * 2 ^ s) :=
        Nat.mul_le_mul (Nat.succ_le_of_lt (wild_lt_two_pow s))
          (Nat.mul_le_mul le_rfl (le_of_lt (wild_lt_two_pow s)))
    _ = 2 ^ ((2 * (n + s) + 4) * s + 2 * s) := by ring

theorem exists_hard (n s : ℕ) (h : (2 * (n + s) + 4) * s + 2 * s < 2 ^ n) :
    ∃ A : Set (Fin n → Bool), ¬ SmallThr n s A := by
  by_contra hall
  push_neg at hall
  have hsurj : Function.Surjective (decodeSet n s) := by
    intro A
    obtain ⟨C, hC, hacc⟩ := hall A
    refine ⟨⟨⟨C.size, Nat.lt_succ_of_le hC⟩, fun i => gateCode (C.gate i), C.out⟩, ?_⟩
    show codeSet n C.size (fun i => gateCode (C.gate i)) C.out = A
    rw [codeSet_spec]
    ext x
    exact hacc x
  have hsurj' : Function.Surjective ((ttEquiv n) ∘ decodeSet n s) :=
    (ttEquiv n).surjective.comp hsurj
  have h1 := Fintype.card_le_of_surjective _ hsurj'
  rw [Fintype.card_fin] at h1
  have h2 := card_codes_le n s
  have h3 : 2 ^ ((2 * (n + s) + 4) * s + 2 * s) < 2 ^ (2 ^ n) :=
    Nat.pow_lt_pow_right (by norm_num) h
  exact absurd (lt_of_le_of_lt (h1.trans h2) h3) (lt_irrefl _)

theorem hardSlice_not_small (n : ℕ) (h : ∃ A : Set (Fin n → Bool), ¬ SmallThr n (hardBound n) A) :
    ¬ SmallThr n (hardBound n) (HardSlice n) := by
  obtain ⟨A, hA⟩ := h
  have hne : ({t : Fin (2 ^ (2 ^ n)) | ¬ SmallThr n (hardBound n) ((ttEquiv n).symm t)}).Nonempty := by
    refine ⟨ttEquiv n A, ?_⟩
    show ¬ SmallThr n (hardBound n) ((ttEquiv n).symm (ttEquiv n A))
    rw [Equiv.symm_apply_apply]
    exact hA
  obtain ⟨t, ht, hmin⟩ := WellFounded.has_min wellFounded_lt _ hne
  have ht' : ¬ SmallThr n (hardBound n) ((ttEquiv n).symm t) := ht
  have hslice : HardSlice n = (ttEquiv n).symm t := by
    ext x
    constructor
    · rintro ⟨t1, h1, hm1, hx⟩
      have heq : t1 = t := by
        rcases lt_trichotomy t1 t with hlt | heq | hgt
        · exact (hmin t1 h1 hlt).elim
        · exact heq
        · exact (ht' (hm1 t hgt)).elim
      subst heq
      exact hx
    · intro hx
      exact ⟨t, ht', fun t' h' => Classical.byContradiction (fun hc => hmin t' hc h'), hx⟩
  rw [hslice]
  exact ht'

theorem mem_hardLang {n : ℕ} (x : Fin n → Bool) :
    List.ofFn x ∈ HardLang ↔ x ∈ HardSlice n := by
  constructor
  · rintro ⟨m, y, hy, hyx⟩
    have hl : m = n := by simpa using congrArg List.length hy
    subst hl
    have hxy := List.ofFn_injective hy
    subst hxy
    exact hyx
  · intro hx
    exact ⟨n, x, rfl, hx⟩

theorem hardBound_pow (j : ℕ) : hardBound (2 ^ j) = 2 ^ (j ^ 2) := by
  unfold hardBound
  rw [Nat.log_pow (by norm_num : 1 < 2)]

theorem quad_lt (i : ℕ) : 2 * (i + 8) ^ 2 + 4 < 2 ^ (i + 8) := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have h2 : 2 ^ (i + 1 + 8) = 2 ^ (i + 8) * 2 := by ring
    rw [h2]
    nlinarith [ih, sq_nonneg i, Nat.zero_le i]

theorem count_aux (N S : ℕ) (hNS : N ≤ S) (hS : 1 ≤ S) :
    (2 * (N + S) + 4) * S + 2 * S ≤ 16 * S ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hNS (Nat.zero_le S),
    mul_le_mul_of_nonneg_right hS (Nat.zero_le S), Nat.zero_le (S * S)]

theorem count_ok (c : ℕ) :
    (2 * (2 ^ (c + 8) + 2 ^ ((c + 8) ^ 2)) + 4) * 2 ^ ((c + 8) ^ 2)
      + 2 * 2 ^ ((c + 8) ^ 2) < 2 ^ (2 ^ (c + 8)) := by
  have hns : 2 ^ (c + 8) ≤ 2 ^ ((c + 8) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have e1 := count_aux _ _ hns Nat.one_le_two_pow
  have e2 : 16 * (2 ^ ((c + 8) ^ 2)) ^ 2 = 2 ^ (2 * (c + 8) ^ 2 + 4) := by ring
  have e3 : 2 ^ (2 * (c + 8) ^ 2 + 4) < 2 ^ (2 ^ (c + 8)) :=
    Nat.pow_lt_pow_right (by norm_num) (quad_lt c)
  calc _ ≤ 16 * (2 ^ ((c + 8) ^ 2)) ^ 2 := e1
    _ = 2 ^ (2 * (c + 8) ^ 2 + 4) := e2
    _ < 2 ^ (2 ^ (c + 8)) := e3

theorem poly_le (c : ℕ) : (2 ^ (c + 8)) ^ c + c ≤ 2 ^ ((c + 8) ^ 2) := by
  have h1 : (2 ^ (c + 8)) ^ c = 2 ^ ((c + 8) * c) := (pow_mul 2 (c + 8) c).symm
  have h2 : c ≤ 2 ^ ((c + 8) * c) :=
    le_trans (le_of_lt (wild_lt_two_pow c)) (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have h3 : 2 ^ ((c + 8) * c) + 2 ^ ((c + 8) * c) = 2 ^ ((c + 8) * c + 1) := by ring
  have h4 : 2 ^ ((c + 8) * c + 1) ≤ 2 ^ ((c + 8) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  rw [h1]
  linarith

theorem main : Hypothesis → Result := by
  intro hyp hD
  obtain ⟨d, c, hc⟩ := hyp HardLang hD
  obtain ⟨C, hsize, -, hacc⟩ := hc (2 ^ (c + 8))
  have hB : hardBound (2 ^ (c + 8)) = 2 ^ ((c + 8) ^ 2) := hardBound_pow (c + 8)
  have hex : ∃ A : Set (Fin (2 ^ (c + 8)) → Bool),
      ¬ SmallThr (2 ^ (c + 8)) (hardBound (2 ^ (c + 8))) A := by
    apply exists_hard
    rw [hB]
    exact count_ok c
  have hsm : SmallThr (2 ^ (c + 8)) (hardBound (2 ^ (c + 8))) (HardSlice (2 ^ (c + 8))) := by
    refine ⟨C, ?_, fun x => (hacc x).trans (mem_hardLang x)⟩
    rw [hB]
    exact le_trans hsize (poly_le c)
  exact hardSlice_not_small _ hex hsm
