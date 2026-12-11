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
/-- For every finite monoid `G`, map `φ : Bool → G` and accepting set `F`, the word problem
`{x | φ(x₁)⋯φ(xₙ) ∈ F}` (hence every regular language) has polynomial-size constant-depth
threshold circuits. -/
def Result : Prop :=
  ∀ (G : Type) [Monoid G] [Fintype G] (φ : Bool → G) (F : Set G),
    InTC0 {x : List Bool | (x.map φ).prod ∈ F}

-- @@ Proof
def encB (b : Bool) : TapeSym 0 := some (Sum.inl b)

def monTrans {Mon : Type} [Monoid Mon] [Fintype Mon] (φ : Bool → Mon)
    (q : Fin (Fintype.card Mon)) :
    TapeSym 0 → Set (Fin (Fintype.card Mon) × TapeSym 0 × Turing.Dir)
  | some (Sum.inl b) =>
      {((Fintype.equivFin Mon) ((Fintype.equivFin Mon).symm q * φ b),
        some (Sum.inl b), Turing.Dir.right)}
  | _ => ∅

def monNTM {Mon : Type} [Monoid Mon] [Fintype Mon] (φ : Bool → Mon) (F : Set Mon) : NTM where
  states := Fintype.card Mon
  extra := 0
  start := Fintype.equivFin Mon 1
  accepting := {q | (Fintype.equivFin Mon).symm q ∈ F}
  trans := monTrans φ

def cfg {Mon : Type} [Monoid Mon] [Fintype Mon] (φ : Bool → Mon) (F : Set Mon)
    (m : Mon) (L : Turing.ListBlank (TapeSym 0)) (w : List Bool) : (monNTM φ F).Cfg :=
  (Fintype.equivFin Mon m, Turing.Tape.mk' L (Turing.ListBlank.mk (w.map encB)))

lemma reach_zero' (M : NTM) (c c' : M.Cfg) : M.Reach 0 c c' ↔ c = c' := Iff.rfl

lemma reach_succ' (M : NTM) (t : ℕ) (c c' : M.Cfg) :
    M.Reach (t + 1) c c' ↔ ∃ e : M.Cfg, M.Step c e ∧ M.Reach t e c' := Iff.rfl

lemma tape_step (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (w : List Bool) :
    Turing.Tape.move Turing.Dir.right
        (Turing.Tape.write (encB b)
          (Turing.Tape.mk' L (Turing.ListBlank.mk ((b :: w).map encB))))
      = Turing.Tape.mk' (L.cons (encB b)) (Turing.ListBlank.mk (w.map encB)) := rfl

lemma step_cons {Mon : Type} [Monoid Mon] [Fintype Mon] (φ : Bool → Mon) (F : Set Mon)
    (m : Mon) (L : Turing.ListBlank (TapeSym 0)) (b : Bool) (w : List Bool)
    (c : (monNTM φ F).Cfg) :
    (monNTM φ F).Step (cfg φ F m L (b :: w)) c ↔
      c = cfg φ F (m * φ b) (L.cons (encB b)) w := by
  have hh : (cfg φ F m L (b :: w)).2.head = some (Sum.inl b) := rfl
  have htr : (monNTM φ F).trans (cfg φ F m L (b :: w)).1 (cfg φ F m L (b :: w)).2.head
      = {(Fintype.equivFin Mon (m * φ b), encB b, Turing.Dir.right)} := by
    rw [hh]
    show monTrans φ (Fintype.equivFin Mon m) (some (Sum.inl b)) = _
    simp only [monTrans, Equiv.symm_apply_apply]
    try rfl
  unfold NTM.Step
  rw [htr]
  constructor
  · rintro ⟨q, a, d, hmem, rfl⟩
    have heq : (q, a, d) =
        ((Fintype.equivFin Mon (m * φ b) : Fin (monNTM φ F).states), encB b,
          Turing.Dir.right) := hmem
    cases heq
    exact Prod.ext rfl (tape_step L b w)
  · rintro rfl
    exact ⟨_, _, _, Set.mem_singleton _, Prod.ext rfl (tape_step L b w).symm⟩

lemma step_nil {Mon : Type} [Monoid Mon] [Fintype Mon] (φ : Bool → Mon) (F : Set Mon)
    (m : Mon) (L : Turing.ListBlank (TapeSym 0)) (c : (monNTM φ F).Cfg) :
    ¬ (monNTM φ F).Step (cfg φ F m L []) c := by
  rintro ⟨q, a, d, hmem, -⟩
  have hh : (cfg φ F m L []).2.head = none := rfl
  rw [hh] at hmem
  change (q, a, d) ∈ (∅ : Set (Fin (Fintype.card Mon) × TapeSym 0 × Turing.Dir)) at hmem
  exact (Set.mem_empty_iff_false _).1 hmem

lemma reach_cfg {Mon : Type} [Monoid Mon] [Fintype Mon] (φ : Bool → Mon) (F : Set Mon) :
    ∀ (w : List Bool) (m : Mon) (L : Turing.ListBlank (TapeSym 0)) (t : ℕ)
      (c : (monNTM φ F).Cfg), (monNTM φ F).Reach t (cfg φ F m L w) c →
      t ≤ w.length ∧ ∃ L', c = cfg φ F (m * ((w.take t).map φ).prod) L' (w.drop t)
  | [], m, L, 0, c, h => by
      rw [reach_zero'] at h
      subst h
      exact ⟨le_refl _, L, by simp⟩
  | [], m, L, t + 1, c, h => by
      obtain ⟨e, he, -⟩ := (reach_succ' _ _ _ _).1 h
      exact absurd he (step_nil φ F m L e)
  | b :: w, m, L, 0, c, h => by
      rw [reach_zero'] at h
      subst h
      exact ⟨Nat.zero_le _, L, by simp⟩
  | b :: w, m, L, t + 1, c, h => by
      obtain ⟨e, he, hr⟩ := (reach_succ' _ _ _ _).1 h
      rw [step_cons] at he
      subst he
      obtain ⟨ht, L', rfl⟩ := reach_cfg φ F w (m * φ b) _ t c hr
      refine ⟨by simp only [List.length_cons]; omega, L', ?_⟩
      simp [mul_assoc]

lemma reach_full {Mon : Type} [Monoid Mon] [Fintype Mon] (φ : Bool → Mon) (F : Set Mon) :
    ∀ (w : List Bool) (m : Mon) (L : Turing.ListBlank (TapeSym 0)),
      ∃ L', (monNTM φ F).Reach w.length (cfg φ F m L w)
        (cfg φ F (m * (w.map φ).prod) L' [])
  | [], m, L => by
      refine ⟨L, ?_⟩
      show (monNTM φ F).Reach 0 _ _
      rw [reach_zero']
      simp
  | b :: w, m, L => by
      obtain ⟨L', h⟩ := reach_full φ F w (m * φ b) (L.cons (encB b))
      refine ⟨L', ?_⟩
      show (monNTM φ F).Reach (w.length + 1) _ _
      rw [reach_succ']
      refine ⟨cfg φ F (m * φ b) (L.cons (encB b)) w, (step_cons φ F m L b w _).2 rfl, ?_⟩
      simpa only [List.map_cons, List.prod_cons, mul_assoc] using h

lemma accepts_iff {Mon : Type} [Monoid Mon] [Fintype Mon] (φ : Bool → Mon) (F : Set Mon)
    (x : List Bool) : (monNTM φ F).Accepts x ↔ (x.map φ).prod ∈ F := by
  constructor
  · rintro ⟨t, c, hr, hhalt, hacc⟩
    have hr' : (monNTM φ F).Reach t (cfg φ F 1 (Turing.ListBlank.mk []) x) c := hr
    obtain ⟨-, L', rfl⟩ := reach_cfg φ F x 1 _ t c hr'
    have hd : x.drop t = [] := by
      rcases hdx : x.drop t with _ | ⟨b, w⟩
      · rfl
      · exfalso
        rw [hdx] at hhalt
        exact hhalt _ ((step_cons φ F _ L' b w _).2 rfl)
    have htk : x.take t = x := by
      simpa [hd] using List.take_append_drop t x
    have hmem : (Fintype.equivFin Mon).symm
        (Fintype.equivFin Mon (1 * ((x.take t).map φ).prod)) ∈ F := hacc
    rw [Equiv.symm_apply_apply, one_mul, htk] at hmem
    exact hmem
  · intro hF
    obtain ⟨L', h⟩ := reach_full φ F x 1 (Turing.ListBlank.mk [])
    refine ⟨x.length, cfg φ F (1 * (x.map φ).prod) L' [], h,
      fun c' => step_nil φ F _ L' c', ?_⟩
    show (Fintype.equivFin Mon).symm (Fintype.equivFin Mon (1 * (x.map φ).prod)) ∈ F
    rw [Equiv.symm_apply_apply, one_mul]
    exact hF

lemma my_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
      have ih := my_le_two_pow n
      have hpos : 0 < 2 ^ n := by positivity
      rw [pow_succ]
      omega

lemma inNEXP {Mon : Type} [Monoid Mon] [Fintype Mon] (φ : Bool → Mon) (F : Set Mon) :
    InNEXP {x : List Bool | (x.map φ).prod ∈ F} := by
  refine ⟨monNTM φ F, 1, fun x => ⟨?_, ?_⟩⟩
  · intro t c hr
    have hr' : (monNTM φ F).Reach t (cfg φ F 1 (Turing.ListBlank.mk []) x) c := hr
    have ht := (reach_cfg φ F x 1 _ t c hr').1
    calc t ≤ x.length := ht
      _ ≤ 2 ^ x.length := my_le_two_pow x.length
      _ ≤ 2 ^ (x.length ^ 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by simp)
  · exact (accepts_iff φ F x).symm

theorem main : Hypothesis → Result := by
  intro hyp G _ _ φ F
  exact hyp _ (inNEXP φ F)
