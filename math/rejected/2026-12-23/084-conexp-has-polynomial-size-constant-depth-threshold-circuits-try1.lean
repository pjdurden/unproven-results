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
/-- coNEXP is contained in non-uniform TC0: every language whose complement lies in
nondeterministic exponential time has polynomial-size constant-depth threshold circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InNEXP Lᶜ → InTC0 L

-- @@ Proof
theorem Gate.holds_congr {W : Type} (u u' : W → Bool) (g : Gate W)
    (h : ∀ w ∈ g.wires, u w = u' w) : g.holds u ↔ g.holds u' := by
  cases g with
  | neg w =>
    have hw : u w = u' w := h w (by simp [Gate.wires])
    show u w = false ↔ u' w = false
    rw [hw]
  | conj S =>
    show (∀ w ∈ S, u w = true) ↔ (∀ w ∈ S, u' w = true)
    constructor
    · intro hu w hw
      rw [← h w hw]
      exact hu w hw
    · intro hu w hw
      rw [h w hw]
      exact hu w hw
  | disj S =>
    show (∃ w ∈ S, u w = true) ↔ (∃ w ∈ S, u' w = true)
    constructor
    · rintro ⟨w, hw, hu⟩
      exact ⟨w, hw, by rw [← h w hw]; exact hu⟩
    · rintro ⟨w, hw, hu⟩
      exact ⟨w, hw, by rw [h w hw]; exact hu⟩
  | thr k S =>
    show k ≤ (S.filter (fun w => u w = true)).card ↔
      k ≤ (S.filter (fun w => u' w = true)).card
    have hS : S.filter (fun w => u w = true) = S.filter (fun w => u' w = true) := by
      apply Finset.filter_congr
      intro w hw
      rw [h w hw]
    rw [hS]

theorem ThrCircuit.val_unique {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v v' : Fin C.size → Bool)
    (hv : ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v))
    (hv' : ∀ i, v' i = true ↔ (C.gate i).holds (Sum.elim x v')) : v = v' := by
  have key : ∀ m, ∀ i, C.level i < m → v i = v' i := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have hh : (C.gate i).holds (Sum.elim x v) ↔ (C.gate i).holds (Sum.elim x v') := by
        apply Gate.holds_congr
        intro w hw
        cases w with
        | inl a => rfl
        | inr j =>
          have hl := C.level_lt i j hw
          show v j = v' j
          exact ih j (by omega)
      apply Bool.eq_iff_iff.mpr
      rw [hv i, hv' i]
      exact hh
  funext i
  exact key (C.level i + 1) i (Nat.lt_succ_self _)

open Classical in
def ThrCircuit.iter {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) : ℕ → Fin C.size → Bool
  | 0 => fun _ => false
  | k + 1 => fun i => decide ((C.gate i).holds (Sum.elim x (ThrCircuit.iter C x k)))

theorem ThrCircuit.iter_succ {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) (k : ℕ)
    (i : Fin C.size) :
    C.iter x (k + 1) i = true ↔ (C.gate i).holds (Sum.elim x (C.iter x k)) := by
  simp [ThrCircuit.iter]

theorem ThrCircuit.iter_stable {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∀ k, ∀ i, C.level i < k → C.iter x k i = C.iter x (k + 1) i := by
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    have hh : (C.gate i).holds (Sum.elim x (C.iter x k)) ↔
        (C.gate i).holds (Sum.elim x (C.iter x (k + 1))) := by
      apply Gate.holds_congr
      intro w hw
      cases w with
      | inl a => rfl
      | inr j =>
        have hl := C.level_lt i j hw
        show C.iter x k j = C.iter x (k + 1) j
        exact ih j (by omega)
    apply Bool.eq_iff_iff.mpr
    rw [C.iter_succ x k i, C.iter_succ x (k + 1) i]
    exact hh

theorem ThrCircuit.val_exists {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    ∃ v : Fin C.size → Bool, ∀ i, v i = true ↔ (C.gate i).holds (Sum.elim x v) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i : Fin C.size, C.level i < N :=
    ⟨Finset.univ.sup (fun i : Fin C.size => C.level i + 1), fun i =>
      Nat.lt_of_succ_le
        (Finset.le_sup (f := fun i : Fin C.size => C.level i + 1) (Finset.mem_univ i))⟩
  refine ⟨C.iter x N, fun i => ?_⟩
  rw [C.iter_stable x N i (hN i), C.iter_succ x N i]

def Gate.map {W V : Type} [DecidableEq V] (f : W → V) : Gate W → Gate V
  | .neg w => .neg (f w)
  | .conj S => .conj (S.image f)
  | .disj S => .disj (S.image f)
  | .thr k S => .thr k (S.image f)

theorem Gate.wires_map {W V : Type} [DecidableEq V] (f : W → V) (g : Gate W) :
    (Gate.map f g).wires = g.wires.image f := by
  cases g <;> simp [Gate.map, Gate.wires]

theorem Gate.holds_map {W V : Type} [DecidableEq V] (f : W → V) (hf : Function.Injective f)
    (u : V → Bool) (g : Gate W) : (Gate.map f g).holds u ↔ g.holds (fun w => u (f w)) := by
  cases g with
  | neg w => exact Iff.rfl
  | conj S =>
    show (∀ y ∈ S.image f, u y = true) ↔ ∀ w ∈ S, u (f w) = true
    constructor
    · intro h w hw
      exact h (f w) (Finset.mem_image_of_mem f hw)
    · intro h y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact h a ha
  | disj S =>
    show (∃ y ∈ S.image f, u y = true) ↔ ∃ w ∈ S, u (f w) = true
    constructor
    · rintro ⟨y, hy, hu⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨a, ha, hu⟩
    · rintro ⟨a, ha, hu⟩
      exact ⟨f a, Finset.mem_image_of_mem f ha, hu⟩
  | thr k S =>
    show k ≤ ((S.image f).filter (fun y => u y = true)).card ↔
      k ≤ (S.filter (fun w => u (f w) = true)).card
    have hS : (S.image f).filter (fun y => u y = true) =
        (S.filter (fun w => u (f w) = true)).image f := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hy⟩
        exact ⟨a, ⟨ha, hy⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hy⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, hy⟩
    rw [hS, Finset.card_image_of_injective _ hf]

theorem inj_aux {n m : ℕ} :
    Function.Injective (Sum.map id (Fin.castSucc : Fin m → Fin (m + 1)) :
      Fin n ⊕ Fin m → Fin n ⊕ Fin (m + 1)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Fin.castSucc_inj]

def negGate {n : ℕ} (C : ThrCircuit n) (i : Fin (C.size + 1)) :
    Gate (Fin n ⊕ Fin (C.size + 1)) :=
  if h : (i : ℕ) < C.size then Gate.map (Sum.map id Fin.castSucc) (C.gate ⟨i, h⟩)
  else Gate.neg (Sum.inr (Fin.castSucc C.out))

def negLevel {n : ℕ} (C : ThrCircuit n) (i : Fin (C.size + 1)) : ℕ :=
  if h : (i : ℕ) < C.size then C.level ⟨i, h⟩ else C.level C.out + 1

theorem negGate_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    negGate C (Fin.castSucc j) = Gate.map (Sum.map id Fin.castSucc) (C.gate j) := by
  unfold negGate
  exact dif_pos (show ((Fin.castSucc j : Fin (C.size + 1)) : ℕ) < C.size from j.isLt)

theorem negGate_last {n : ℕ} (C : ThrCircuit n) :
    negGate C (Fin.last C.size) = Gate.neg (Sum.inr (Fin.castSucc C.out)) := by
  unfold negGate
  exact dif_neg (show ¬ ((Fin.last C.size : Fin (C.size + 1)) : ℕ) < C.size from lt_irrefl _)

theorem negLevel_castSucc {n : ℕ} (C : ThrCircuit n) (j : Fin C.size) :
    negLevel C (Fin.castSucc j) = C.level j := by
  unfold negLevel
  exact dif_pos (show ((Fin.castSucc j : Fin (C.size + 1)) : ℕ) < C.size from j.isLt)

theorem negLevel_last {n : ℕ} (C : ThrCircuit n) :
    negLevel C (Fin.last C.size) = C.level C.out + 1 := by
  unfold negLevel
  exact dif_neg (show ¬ ((Fin.last C.size : Fin (C.size + 1)) : ℕ) < C.size from lt_irrefl _)

theorem negate_level_lt {n : ℕ} (C : ThrCircuit n) :
    ∀ i j : Fin (C.size + 1), Sum.inr j ∈ (negGate C i).wires →
      negLevel C j < negLevel C i := by
  intro i j hw
  induction i using Fin.lastCases with
  | last =>
    rw [negGate_last] at hw
    have hj : j = Fin.castSucc C.out := by
      simpa [Gate.wires] using hw
    subst hj
    rw [negLevel_castSucc, negLevel_last]
    exact Nat.lt_succ_self _
  | cast i =>
    rw [negGate_castSucc, Gate.wires_map] at hw
    obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hw
    cases a with
    | inl b => simp at hfa
    | inr j' =>
      have hj : j = Fin.castSucc j' := by
        simp only [Sum.map_inr, Sum.inr.injEq] at hfa
        exact hfa.symm
      subst hj
      rw [negLevel_castSucc, negLevel_castSucc]
      exact C.level_lt i j' ha

def ThrCircuit.negate {n : ℕ} (C : ThrCircuit n) : ThrCircuit n where
  size := C.size + 1
  gate := negGate C
  out := Fin.last C.size
  level := negLevel C
  level_lt := negate_level_lt C

theorem negLevel_lt {n d : ℕ} (C : ThrCircuit n) (hlev : ∀ i, C.level i < d) :
    ∀ i : Fin (C.size + 1), negLevel C i < d + 1 := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [negLevel_last]
    have := hlev C.out
    omega
  | cast i =>
    rw [negLevel_castSucc]
    have := hlev i
    omega

theorem negate_restrict {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool)
    (v' : Fin (C.size + 1) → Bool)
    (hv' : ∀ i, v' i = true ↔ (negGate C i).holds (Sum.elim x v')) :
    ∀ j, v' (Fin.castSucc j) = true ↔
      (C.gate j).holds (Sum.elim x (fun j => v' (Fin.castSucc j))) := by
  intro j
  rw [hv', negGate_castSucc, Gate.holds_map _ inj_aux]
  apply Gate.holds_congr
  intro w _
  cases w <;> rfl

theorem negate_accepts {n : ℕ} (C : ThrCircuit n) (x : Fin n → Bool) :
    C.negate.Accepts x ↔ ¬ C.Accepts x := by
  constructor
  · rintro ⟨v', hv', hout⟩ ⟨w, hw, hwout⟩
    have hv'' : ∀ i : Fin (C.size + 1), v' i = true ↔
        (negGate C i).holds (Sum.elim x v') := hv'
    have hres := negate_restrict C x v' hv''
    have heq := C.val_unique x (fun j => v' (Fin.castSucc j)) w hres hw
    have hlast := hv'' (Fin.last C.size)
    rw [negGate_last] at hlast
    have hout' : v' (Fin.last C.size) = true := hout
    have h1 : v' (Fin.castSucc C.out) = false := hlast.mp hout'
    have h2 : v' (Fin.castSucc C.out) = true := (congrFun heq C.out).trans hwout
    rw [h1] at h2
    cases h2
  · intro hna
    obtain ⟨v', hv'⟩ := C.negate.val_exists x
    have hv'' : ∀ i : Fin (C.size + 1), v' i = true ↔
        (negGate C i).holds (Sum.elim x v') := hv'
    refine ⟨v', hv', ?_⟩
    have hlast := hv'' (Fin.last C.size)
    rw [negGate_last] at hlast
    show v' (Fin.last C.size) = true
    apply hlast.mpr
    show v' (Fin.castSucc C.out) = false
    cases hc : v' (Fin.castSucc C.out) with
    | false => rfl
    | true =>
      exact (hna ⟨fun j => v' (Fin.castSucc j), negate_restrict C x v' hv'', hc⟩).elim

theorem pow_aux (n c : ℕ) : n ^ c ≤ n ^ (c + 2) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · rw [zero_pow (by omega : c ≠ 0)]
      exact Nat.zero_le _
  · have h : n ^ c ≤ n ^ (c + 2) := Nat.pow_le_pow_right hn (by omega)
    exact Nat.le_succ_of_le h

theorem tc0_compl (L : Set (List Bool)) (h : InTC0 L) : InTC0 Lᶜ := by
  obtain ⟨d, c, hC⟩ := h
  refine ⟨d + 1, c + 2, fun n => ?_⟩
  obtain ⟨C, hsize, hlev, hacc⟩ := hC n
  refine ⟨C.negate, ?_, ?_, ?_⟩
  · show C.size + 1 ≤ n ^ (c + 2) + (c + 2)
    have h1 := pow_aux n c
    omega
  · exact negLevel_lt C hlev
  · intro x
    rw [negate_accepts, hacc, Set.mem_compl_iff]

theorem main : Hypothesis → Result := by
  intro hyp L hL
  have h := tc0_compl _ (hyp _ hL)
  rwa [compl_compl] at h

theorem reverse : Result → Hypothesis := by
  intro hres L hL
  have h1 : InNEXP (Lᶜ)ᶜ := by rwa [compl_compl]
  have h2 := tc0_compl _ (hres _ h1)
  rwa [compl_compl] at h2
