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
/-- The number whose binary digits (least significant first) are the letters of the word. -/
def wordVal : List Bool → ℕ
  | [] => 0
  | b :: w => (if b = true then 1 else 0) + 2 * wordVal w

/-- The truth table coded by `T` is true at the word `w`: the binary digit of `T`
at position `wordVal w` is one. -/
def TableBit (T : ℕ) (w : List Bool) : Prop := T / 2 ^ wordVal w % 2 = 1

/-- Every threshold circuit with at most `2^(n/4)` gates agrees with the table on
fewer than three quarters of the inputs of length `n`. -/
def HardTable (n T : ℕ) : Prop :=
  ∀ C : ThrCircuit n, C.size ≤ 2 ^ (n / 4) →
    4 * Set.ncard {x : Fin n → Bool | TableBit T (List.ofFn x) ↔ C.Accepts x} < 3 * 2 ^ n

/-- The least code of a hard table. -/
def firstHard (n : ℕ) : ℕ := sInf {T : ℕ | HardTable n T}

/-- The language whose slice at length `n` is the first hard table. -/
def hardLang : Set (List Bool) := {w | TableBit (firstHard w.length) w}

/-- Every NEXP language agrees with `hardLang` on fewer than three quarters of the
words of length `n`, for all large `n`. -/
def Result : Prop :=
  ∀ A : Set (List Bool), InNEXP A → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    4 * Set.ncard {x : Fin n → Bool | List.ofFn x ∈ hardLang ↔ List.ofFn x ∈ A} < 3 * 2 ^ n

-- @@ Proof
lemma growth (c : ℕ) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → n ^ c + c ≤ 2 ^ (n / 4) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((8 : ℝ) ^ c + (c : ℝ)) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h _ hpos
  refine ⟨4 * N + 4, fun n hn => ?_⟩
  have hm : N ≤ n / 4 := by omega
  have hm1 : 1 ≤ n / 4 := by omega
  have hn8 : n ≤ 8 * (n / 4) := by omega
  obtain ⟨m, hmdef⟩ : ∃ m, m = n / 4 := ⟨_, rfl⟩
  rw [← hmdef] at hm hm1 hn8 ⊢
  have h1 := hN m hm
  rw [Real.dist_eq, sub_zero] at h1
  have h2 : (m : ℝ) ^ c / (2 : ℝ) ^ m < 1 / ((8 : ℝ) ^ c + (c : ℝ)) :=
    lt_of_le_of_lt (le_abs_self _) h1
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h2
  have h3 : m ^ c * (8 ^ c + c) < 2 ^ m := by exact_mod_cast h2
  have h4 : n ^ c ≤ 8 ^ c * m ^ c := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hn8 c
  have h5 : 1 ≤ m ^ c := Nat.one_le_pow c m hm1
  have h6 : c ≤ m ^ c * c := le_mul_of_one_le_left (Nat.zero_le c) h5
  calc n ^ c + c ≤ 8 ^ c * m ^ c + m ^ c * c := Nat.add_le_add h4 h6
    _ = m ^ c * (8 ^ c + c) := by ring
    _ ≤ 2 ^ m := h3.le

lemma lin_le_pow : ∀ m : ℕ, 5 ≤ m → 8 * m + 9 ≤ 2 * 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

lemma numer (n : ℕ) (hn : 24 ≤ n) :
    2 ^ (n / 4) * (2 * n + 2 * 2 ^ (n / 4) + 3) ≤ 2 ^ (n - 3) := by
  have hm6 : 6 ≤ n / 4 := by omega
  have hu : n ≤ 4 * (n / 4) + 3 := by omega
  have hl : 4 * (n / 4) ≤ n := by omega
  obtain ⟨m, hmdef⟩ : ∃ m, m = n / 4 := ⟨_, rfl⟩
  rw [← hmdef] at hm6 hu hl ⊢
  have key := lin_le_pow m (by omega)
  have h1 : 2 * n + 2 * 2 ^ m + 3 ≤ 4 * 2 ^ m := by omega
  calc 2 ^ m * (2 * n + 2 * 2 ^ m + 3) ≤ 2 ^ m * (4 * 2 ^ m) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (2 * m + 2) := by
        rw [pow_add, two_mul, pow_add]
        ring
    _ ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma cnt (R e K B : ℕ) (hR : 1 ≤ R) (he : e ≤ R) (hK : K ≤ 2 ^ e)
    (hB : B * 3 ^ (6 * R) ≤ 4 ^ (8 * R)) : K * B < 2 ^ (8 * R) := by
  by_contra hcon
  have h : 2 ^ (8 * R) ≤ K * B := Nat.le_of_not_lt hcon
  have a : (2 : ℕ) ^ (8 * R) * 3 ^ (6 * R) = 186624 ^ R := by
    rw [pow_mul (2 : ℕ) 8 R, pow_mul (3 : ℕ) 6 R, ← mul_pow]
    norm_num
  have b : (2 : ℕ) ^ R * 4 ^ (8 * R) = 131072 ^ R := by
    rw [pow_mul (4 : ℕ) 8 R, ← mul_pow]
    norm_num
  have hK' : K ≤ 2 ^ R := hK.trans (Nat.pow_le_pow_right (by norm_num) he)
  have h1 : (186624 : ℕ) ^ R ≤ 131072 ^ R := by
    rw [← a, ← b]
    calc 2 ^ (8 * R) * 3 ^ (6 * R) ≤ (K * B) * 3 ^ (6 * R) := Nat.mul_le_mul_right _ h
      _ = K * (B * 3 ^ (6 * R)) := Nat.mul_assoc _ _ _
      _ ≤ 2 ^ R * 4 ^ (8 * R) := Nat.mul_le_mul hK' hB
  have h2 : (131072 : ℕ) ^ R < 186624 ^ R :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  exact absurd h1 (Nat.not_le_of_lt h2)

lemma ball {X : Type} [Fintype X] [DecidableEq X] (g : X → Bool) (a : ℕ) :
    (Finset.univ.filter (fun f : X → Bool =>
      a ≤ (Finset.univ.filter (fun x => f x = g x)).card)).card * 3 ^ a
      ≤ 4 ^ (Fintype.card X) := by
  have hsum : (∑ f : X → Bool, ∏ x : X, (if f x = g x then (3 : ℕ) else 1))
      = 4 ^ (Fintype.card X) := by
    have h := Finset.prod_univ_sum (fun _ : X => (Finset.univ : Finset Bool))
      (fun x b => if b = g x then (3 : ℕ) else 1)
    rw [Fintype.piFinset_univ] at h
    refine Eq.trans h.symm ?_
    have h1 : ∀ x : X, (∑ b : Bool, (if b = g x then (3 : ℕ) else 1)) = 4 := by
      intro x
      rw [Fintype.sum_bool]
      cases g x <;> first | rfl | simp
    simp only [h1, Finset.prod_const, Finset.card_univ]
  have hprod : ∀ f : X → Bool, (∏ x : X, (if f x = g x then (3 : ℕ) else 1))
      = 3 ^ (Finset.univ.filter (fun x => f x = g x)).card := by
    intro f
    rw [Finset.prod_ite]
    simp
  calc (Finset.univ.filter (fun f : X → Bool =>
      a ≤ (Finset.univ.filter (fun x => f x = g x)).card)).card * 3 ^ a
      = ∑ f ∈ Finset.univ.filter (fun f : X → Bool =>
          a ≤ (Finset.univ.filter (fun x => f x = g x)).card), 3 ^ a := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ f ∈ Finset.univ.filter (fun f : X → Bool =>
          a ≤ (Finset.univ.filter (fun x => f x = g x)).card),
          ∏ x : X, (if f x = g x then (3 : ℕ) else 1) := by
        refine Finset.sum_le_sum (fun f hf => ?_)
        rw [hprod f]
        exact Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.1 hf).2
    _ ≤ ∑ f : X → Bool, ∏ x : X, (if f x = g x then (3 : ℕ) else 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 4 ^ (Fintype.card X) := hsum

/-- Gate codes: a wire set and a set of permitted counts. -/
abbrev Code (n t : ℕ) : Type := Finset (Fin n ⊕ Fin t) × (Fin (n + t + 1) → Bool)

def codeHolds {n t : ℕ} (c : Code n t) (u : Fin n ⊕ Fin t → Bool) : Prop :=
  ∃ k : Fin (n + t + 1), k.val = (c.1.filter (fun w => u w = true)).card ∧ c.2 k = true

def gcond {W : Type} : Gate W → ℕ → Prop
  | .neg _, k => k = 0
  | .conj S, k => k = S.card
  | .disj _, k => 1 ≤ k
  | .thr j _, k => j ≤ k

lemma gcond_iff {W : Type} (u : W → Bool) (g : Gate W) :
    g.holds u ↔ gcond g ((g.wires.filter (fun w => u w = true)).card) := by
  cases g with
  | neg w =>
    show u w = false ↔ (({w} : Finset W).filter (fun w => u w = true)).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp
  | conj S =>
    show (∀ w ∈ S, u w = true) ↔ (S.filter (fun w => u w = true)).card = S.card
    constructor
    · intro h
      rw [Finset.filter_eq_self.2 (fun w hw => h w hw)]
    · intro h w hw
      have he : S.filter (fun w => u w = true) = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (le_of_eq h.symm)
      rw [← he] at hw
      exact (Finset.mem_filter.1 hw).2
  | disj S =>
    show (∃ w ∈ S, u w = true) ↔ 1 ≤ (S.filter (fun w => u w = true)).card
    constructor
    · rintro ⟨w, hw, h⟩
      exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, h⟩⟩
    · intro h
      obtain ⟨w, hw⟩ := Finset.card_pos.1 h
      exact ⟨w, (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩
  | thr k S => exact Iff.rfl

def toCode {n t : ℕ} (g : Gate (Fin n ⊕ Fin t)) : Code n t :=
  (g.wires, fun k => @decide (gcond g k.val) (Classical.propDecidable _))

lemma toCode_holds {n t : ℕ} (g : Gate (Fin n ⊕ Fin t)) (u : Fin n ⊕ Fin t → Bool) :
    codeHolds (toCode g) u ↔ g.holds u := by
  rw [gcond_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    have h' : gcond g k.val := @of_decide_eq_true _ (Classical.propDecidable _) h
    rw [hk] at h'
    exact h'
  · intro h
    have hlt : (g.wires.filter (fun w => u w = true)).card < n + t + 1 := by
      have h1 := Finset.card_le_univ (g.wires.filter (fun w => u w = true))
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
      exact Nat.lt_succ_of_le h1
    exact ⟨⟨_, hlt⟩, rfl, @decide_eq_true _ (Classical.propDecidable _) h⟩

/-- Descriptions of circuits with at most `s` gates. -/
abbrev Desc (n s : ℕ) : Type :=
  Σ t : Fin (s + 1), (Fin t.val → Code n t.val) × Fin t.val

def evalFn {n s : ℕ} (p : Desc n s) : (Fin n → Bool) → Bool := fun x =>
  @decide (∃ v : Fin p.1.val → Bool,
    (∀ i, v i = true ↔ codeHolds (p.2.1 i) (Sum.elim x v)) ∧ v p.2.2 = true)
    (Classical.propDecidable _)

def descOf {n s : ℕ} (C : ThrCircuit n) (h : C.size ≤ s) : Desc n s :=
  ⟨⟨C.size, Nat.lt_succ_of_le h⟩, (fun i => toCode (C.gate i), C.out)⟩

lemma evalFn_iff {n s : ℕ} (C : ThrCircuit n) (h : C.size ≤ s) (x : Fin n → Bool) :
    evalFn (descOf C h) x = true ↔ C.Accepts x := by
  have h0 : evalFn (descOf C h) x = true ↔ (∃ v : Fin C.size → Bool,
      (∀ i, v i = true ↔ codeHolds (toCode (C.gate i)) (Sum.elim x v)) ∧ v C.out = true) :=
    ⟨fun hh => @of_decide_eq_true _ (Classical.propDecidable _) hh,
      fun hh => @decide_eq_true _ (Classical.propDecidable _) hh⟩
  rw [h0]
  constructor
  · rintro ⟨v, hv, ho⟩
    exact ⟨v, fun i => (hv i).trans (toCode_holds _ _), ho⟩
  · rintro ⟨v, hv, ho⟩
    exact ⟨v, fun i => (hv i).trans (toCode_holds _ _).symm, ho⟩

lemma succ_le_two_pow : ∀ s : ℕ, s + 1 ≤ 2 ^ s := by
  intro s
  induction s with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

lemma card_code (n t : ℕ) : Fintype.card (Code n t) = 2 ^ (n + t) * 2 ^ (n + t + 1) := by
  show Fintype.card (Finset (Fin n ⊕ Fin t) × (Fin (n + t + 1) → Bool)) = _
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_sum,
    Fintype.card_bool]
  simp only [Fintype.card_fin]

lemma card_each (n s : ℕ) (t : Fin (s + 1)) :
    Fintype.card ((Fin t.val → Code n t.val) × Fin t.val)
      ≤ 2 ^ (s * (2 * n + 2 * s + 1)) * 2 ^ s := by
  have ht : t.val ≤ s := Nat.lt_succ_iff.1 t.2
  have e : (2 : ℕ) ^ (n + t.val) * 2 ^ (n + t.val + 1) = 2 ^ (2 * n + 2 * t.val + 1) := by
    rw [← pow_add]
    congr 1
    ring
  rw [Fintype.card_prod, Fintype.card_fun, card_code, Fintype.card_fin, e, ← pow_mul]
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_right (by norm_num)
    rw [Nat.mul_comm s (2 * n + 2 * s + 1)]
    exact Nat.mul_le_mul (by omega) ht
  · have := succ_le_two_pow s
    omega

lemma card_desc (n s : ℕ) : Fintype.card (Desc n s) ≤ 2 ^ (s * (2 * n + 2 * s + 3)) := by
  show Fintype.card (Σ t : Fin (s + 1), (Fin t.val → Code n t.val) × Fin t.val) ≤ _
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum (fun t _ => card_each n s t)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc (s + 1) * (2 ^ (s * (2 * n + 2 * s + 1)) * 2 ^ s)
      ≤ 2 ^ s * (2 ^ (s * (2 * n + 2 * s + 1)) * 2 ^ s) :=
        Nat.mul_le_mul_right _ (succ_le_two_pow s)
    _ = 2 ^ (s * (2 * n + 2 * s + 3)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring

lemma bool_iff : ∀ a b : Bool, (a = true ↔ b = true) ↔ a = b := by decide

lemma exists_fn (n : ℕ) (hn : 24 ≤ n) : ∃ f : (Fin n → Bool) → Bool,
    ∀ C : ThrCircuit n, C.size ≤ 2 ^ (n / 4) →
      4 * Set.ncard {x : Fin n → Bool | f x = true ↔ C.Accepts x} < 3 * 2 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have he := numer (k + 3) hn
  rw [Nat.add_sub_cancel] at he
  generalize hs : 2 ^ ((k + 3) / 4) = s at he ⊢
  have hpow : (2 : ℕ) ^ (k + 3) = 8 * 2 ^ k := by ring
  have hcX : Fintype.card (Fin (k + 3) → Bool) = 8 * 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hpow]
  have hcF : Fintype.card ((Fin (k + 3) → Bool) → Bool) = 2 ^ (8 * 2 ^ k) := by
    rw [Fintype.card_fun, hcX, Fintype.card_bool]
  have hR : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [hpow]
  generalize 2 ^ k = R at he hcX hcF hR ⊢
  let Bl : Desc (k + 3) s → Finset ((Fin (k + 3) → Bool) → Bool) := fun p =>
    Finset.univ.filter (fun f : (Fin (k + 3) → Bool) → Bool =>
      6 * R ≤ (Finset.univ.filter (fun x => f x = evalFn p x)).card)
  have hBl : ∀ p, (Bl p).card ≤ 4 ^ (8 * R) / 3 ^ (6 * R) := by
    intro p
    have h := ball (evalFn p) (6 * R)
    rw [hcX] at h
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))).2 h
  have hle : (Finset.univ.biUnion Bl).card
      ≤ (Finset.univ : Finset (Desc (k + 3) s)).card * (4 ^ (8 * R) / 3 ^ (6 * R)) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => hBl p)
  have hlt : (Finset.univ.biUnion Bl).card < 2 ^ (8 * R) := by
    refine lt_of_le_of_lt hle ?_
    rw [Finset.card_univ]
    exact cnt R _ _ _ hR he (card_desc (k + 3) s) (Nat.div_mul_le_self _ _)
  obtain ⟨f, hf⟩ : ∃ f, f ∉ Finset.univ.biUnion Bl := by
    by_contra hcon
    have hall : ∀ f, f ∈ Finset.univ.biUnion Bl := fun f => by
      by_contra h
      exact hcon ⟨f, h⟩
    rw [Finset.eq_univ_iff_forall.2 hall, Finset.card_univ, hcF] at hlt
    exact lt_irrefl _ hlt
  refine ⟨f, fun C hC => ?_⟩
  have hnot : ¬ 6 * R ≤
      (Finset.univ.filter (fun x => f x = evalFn (descOf C hC) x)).card := by
    intro h
    exact hf (Finset.mem_biUnion.2
      ⟨descOf C hC, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  have hset : {x : Fin (k + 3) → Bool | f x = true ↔ C.Accepts x}
      = ((Finset.univ.filter (fun x => f x = evalFn (descOf C hC) x) :
          Finset (Fin (k + 3) → Bool)) : Set (Fin (k + 3) → Bool)) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_filter]
    have h1 : (f x = true ↔ C.Accepts x) ↔ f x = evalFn (descOf C hC) x :=
      (iff_congr Iff.rfl (evalFn_iff C hC x).symm).trans (bool_iff _ _)
    exact ⟨fun h => ⟨Finset.mem_univ _, h1.1 h⟩, fun h => h1.2 h.2⟩
  rw [hset]
  first
    | rw [Set.ncard_coe_finset]
    | rw [Set.ncard_coe_Finset]
  omega

lemma realize : ∀ (N : ℕ) (p : ℕ → Bool),
    ∃ T : ℕ, ∀ i, i < N → (T / 2 ^ i % 2 = 1 ↔ p i = true) := by
  intro N
  induction N with
  | zero => exact fun p => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    intro p
    obtain ⟨T, hT⟩ := ih (fun i => p (i + 1))
    refine ⟨(if p 0 = true then 1 else 0) + 2 * T, fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one]
      by_cases h : p 0 = true
      · rw [if_pos h]
        exact ⟨fun _ => h, fun _ => by omega⟩
      · rw [if_neg h]
        exact ⟨fun hh => by exfalso; omega, fun hh => absurd hh h⟩
    | succ i =>
      have hd : ((if p 0 = true then 1 else 0) + 2 * T) / 2 = T := by
        split <;> omega
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hd]
      exact hT i (by omega)

lemma bitval (b : Bool) : (b = true ∧ (if b = true then 1 else 0 : ℕ) = 1) ∨
    (b = false ∧ (if b = true then 1 else 0 : ℕ) = 0) := by
  cases b <;> simp

lemma wordVal_inj : ∀ w w' : List Bool, w.length = w'.length →
    wordVal w = wordVal w' → w = w' := by
  intro w
  induction w with
  | nil =>
    intro w' hl _
    cases w' with
    | nil => rfl
    | cons b' w' => simp at hl
  | cons b w ih =>
    intro w' hl hv
    cases w' with
    | nil => simp at hl
    | cons b' w' =>
      have hl' : w.length = w'.length := by simpa using hl
      simp only [wordVal] at hv
      have h2 : wordVal w = wordVal w' := by
        rcases bitval b with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
          rcases bitval b' with ⟨h3, e2⟩ | ⟨h3, e2⟩ <;>
          rw [e1, e2] at hv <;> omega
      have hb : b = b' := by
        rcases bitval b with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
          rcases bitval b' with ⟨h3, e2⟩ | ⟨h3, e2⟩ <;>
          rw [e1, e2] at hv <;>
          first
            | (exfalso; omega)
            | exact h1.trans h3.symm
      rw [hb, ih w' hl' h2]

lemma exists_table (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ T : ℕ, ∀ x : Fin n → Bool, TableBit T (List.ofFn x) ↔ f x = true := by
  classical
  obtain ⟨T, hT⟩ := realize
    ((Finset.univ : Finset (Fin n → Bool)).sup (fun x => wordVal (List.ofFn x)) + 1)
    (fun i => decide (∃ x : Fin n → Bool, wordVal (List.ofFn x) = i ∧ f x = true))
  refine ⟨T, fun x => (hT (wordVal (List.ofFn x)) (Nat.lt_succ_of_le
    (Finset.le_sup (f := fun x : Fin n → Bool => wordVal (List.ofFn x))
      (Finset.mem_univ x)))).trans ?_⟩
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hf⟩
    have hyx : y = x := List.ofFn_injective (wordVal_inj _ _ (by simp) hy)
    rw [← hyx]
    exact hf
  · intro h
    exact ⟨x, rfl, h⟩

lemma exists_hard (n : ℕ) (hn : 24 ≤ n) : Set.Nonempty {T : ℕ | HardTable n T} := by
  obtain ⟨f, hf⟩ := exists_fn n hn
  obtain ⟨T, hT⟩ := exists_table n f
  refine ⟨T, ?_⟩
  intro C hC
  have hset : {x : Fin n → Bool | TableBit T (List.ofFn x) ↔ C.Accepts x}
      = {x : Fin n → Bool | f x = true ↔ C.Accepts x} :=
    Set.ext fun x => iff_congr (hT x) Iff.rfl
  rw [hset]
  exact hf C hC

theorem main : Hypothesis → Result := by
  intro hyp A hA
  obtain ⟨d, c, h⟩ := hyp A hA
  obtain ⟨n0, hn0⟩ := growth c
  refine ⟨max n0 24, fun n hn => ?_⟩
  obtain ⟨C, hs, _, hC⟩ := h n
  have hhard : HardTable n (firstHard n) :=
    Nat.sInf_mem (exists_hard n (le_trans (le_max_right _ _) hn))
  have hlt := hhard C (hs.trans (hn0 n (le_trans (le_max_left _ _) hn)))
  have hm : ∀ x : Fin n → Bool,
      List.ofFn x ∈ hardLang ↔ TableBit (firstHard n) (List.ofFn x) := by
    intro x
    show TableBit (firstHard (List.ofFn x).length) (List.ofFn x) ↔ _
    rw [List.length_ofFn]
  have hset : {x : Fin n → Bool | List.ofFn x ∈ hardLang ↔ List.ofFn x ∈ A}
      = {x : Fin n → Bool | TableBit (firstHard n) (List.ofFn x) ↔ C.Accepts x} :=
    Set.ext fun x => iff_congr (hm x) (hC x).symm
  rw [hset]
  exact hlt
