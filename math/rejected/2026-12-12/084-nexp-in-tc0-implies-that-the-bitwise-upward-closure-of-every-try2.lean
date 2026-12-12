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
/-- The upward closure of a language under the bitwise order: `x` is in it when
some `z ∈ L` of the same length has every `1` of `z` also set in `x`. -/
def UpClosure (L : Set (List Bool)) : Set (List Bool) :=
  {x | ∃ z ∈ L, z.length = x.length ∧
    ∀ i : ℕ, z.getD i false = true → x.getD i false = true}

/-- Upward closures of NEXP languages have polynomial-size constant-depth
threshold circuits. -/
def Result : Prop :=
  ∀ L : Set (List Bool), InNEXP L → InTC0 (UpClosure L)

-- @@ Proof
open Turing

theorem ifp {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ifn {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem tapeExt {G : Type} [Inhabited G] (T T' : Tape G) (h : ∀ i, T.nth i = T'.nth i) :
    T = T' := by
  obtain ⟨a, L, R⟩ := T
  obtain ⟨a', L', R'⟩ := T'
  have h0 := h 0
  simp [Tape.nth] at h0
  subst h0
  congr 1
  · apply ListBlank.ext; intro n; have := h (Int.negSucc n); simp [Tape.nth] at this; exact this
  · apply ListBlank.ext; intro n; exact h ((n+1:ℕ):ℤ)

theorem mk1_nth_nat {G : Type} [Inhabited G] (l : List G) (n : ℕ) :
    (Tape.mk₁ l).nth n = l.getI n := by
  simp only [Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat, ListBlank.nth_mk]

theorem mk1_nth_neg {G : Type} [Inhabited G] (l : List G) (n : ℕ) :
    (Tape.mk₁ l).nth (Int.negSucc n) = default := by
  simp only [Tape.mk₁, Tape.mk₂, Tape.mk', Tape.nth, ListBlank.tail_mk]
  show ListBlank.nth (ListBlank.mk ([] : List G)) n = default
  rw [ListBlank.nth_mk]
  cases n <;> rfl

theorem back_eq {G : Type} [Inhabited G] (T : Tape G) (a : G) :
    (((T.write a).move Dir.right).write ((T.write a).move Dir.right).head).move Dir.left
      = T.write a := by
  rw [Tape.write_self, Tape.move_right_left]

theorem tw_ww {G : Type} [Inhabited G] (T : Tape G) (a b : G) :
    (T.write a).write b = T.write b := by
  cases T; rfl

def opp : Dir → Dir
  | Dir.left => Dir.right
  | Dir.right => Dir.left

theorem pre_eq {G : Type} [Inhabited G] (X : Tape G) (d : Dir) (w m : G)
    (hw : (X.move (opp d)).head = w) :
    ((((X.move (opp d)).write m).write w).move d) = X := by
  cases d
  · simp only [opp] at hw ⊢
    subst hw
    rw [tw_ww, Tape.write_self, Tape.move_right_left]
  · simp only [opp] at hw ⊢
    subst hw
    rw [tw_ww, Tape.write_self, Tape.move_left_right]

theorem nth_wl {G : Type} [Inhabited G] (T : Tape G) (a : G) (i : ℤ) :
    ((T.write a).move Dir.left).nth i = if i = 1 then a else T.nth (i - 1) := by
  rw [Tape.move_left_nth, Tape.write_nth]
  by_cases h : i = 1
  · subst h
    simp
  · have h' : i - 1 ≠ 0 := by omega
    rw [ifn h', ifn h]

theorem nth_wr {G : Type} [Inhabited G] (T : Tape G) (a : G) (i : ℤ) :
    ((T.write a).move Dir.right).nth i = if i = -1 then a else T.nth (i + 1) := by
  rw [Tape.move_right_nth, Tape.write_nth]
  by_cases h : i = -1
  · subst h
    simp
  · have h' : i + 1 ≠ 0 := by omega
    rw [ifn h', ifn h]

def enc {g : ℕ} : TapeSym g → TapeSym (g + 2)
  | none => none
  | some (Sum.inl b) => some (Sum.inr ⟨if b then 1 else 0, by split <;> omega⟩)
  | some (Sum.inr i) => some (Sum.inr ⟨i.val + 2, by omega⟩)

def dec {g : ℕ} : TapeSym (g + 2) → TapeSym g
  | none => none
  | some (Sum.inl b) => some (Sum.inl b)
  | some (Sum.inr j) =>
      if h : j.val < 2 then some (Sum.inl (decide (j.val = 1)))
      else some (Sum.inr ⟨j.val - 2, by omega⟩)

theorem enc_inj {g : ℕ} {m m' : TapeSym g} (h : enc m = enc m') : m = m' := by
  rcases m with _ | b | i <;> rcases m' with _ | b' | i' <;>
    simp only [enc, Option.some.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] at h ⊢
  · cases b <;> cases b' <;> simp_all
  · cases b <;> simp at h
  · cases b' <;> simp at h
  · omega

theorem enc_dec {g : ℕ} (j : Fin (g + 2)) : (some (Sum.inr j) : TapeSym (g+2)) =
    enc (dec (some (Sum.inr j))) := by
  by_cases h : j.val < 2
  · simp only [dec, h, dite_true, enc, Option.some.injEq, Sum.inr.injEq, Fin.ext_iff]
    have : j.val = 0 ∨ j.val = 1 := by omega
    rcases this with h0 | h0 <;> simp [h0]
  · simp only [dec, h, dite_false, enc, Option.some.injEq, Sum.inr.injEq, Fin.ext_iff]
    omega

theorem enc_ne_inl {g : ℕ} (m : TapeSym g) (b : Bool) : enc m ≠ some (Sum.inl b) := by
  rcases m with _ | b | i <;> simp [enc]

/-- Relation between a simulating cell and a simulated cell. -/
def RS {g : ℕ} (a' : TapeSym (g + 2)) (m : TapeSym g) : Prop :=
  a' = enc m ∨ ∃ b' b, a' = some (Sum.inl b') ∧ m = some (Sum.inl b) ∧ (b = true → b' = true)

theorem RS_enc {g : ℕ} {w m : TapeSym g} (h : RS (enc w) m) : m = w := by
  rcases h with h | ⟨b', b, h, -⟩
  · exact (enc_inj h).symm
  · exact absurd h (enc_ne_inl _ _)

theorem RS_dec {g : ℕ} (a' : TapeSym (g + 2)) : RS a' (dec a') := by
  rcases a' with _ | b | j
  · left; rfl
  · right; exact ⟨b, b, rfl, rfl, id⟩
  · left; exact enc_dec j

theorem RS_none {g : ℕ} {m : TapeSym g} (h : RS none m) : m = none := by
  rcases h with h | ⟨b', b, h, -⟩
  · revert h
    rcases m with _ | b | i <;> intro h
    · rfl
    · exact absurd h (by simp [enc])
    · exact absurd h (by simp [enc])
  · exact absurd h (by simp)

theorem RS_orig {g : ℕ} {m : TapeSym g} {b' : Bool} (h : RS (some (Sum.inl b')) m) :
    ∃ b, m = some (Sum.inl b) ∧ (b = true → b' = true) := by
  rcases h with h | ⟨c', b, h, hm, hb⟩
  · exact absurd h.symm (enc_ne_inl _ _)
  · simp at h; subst h; exact ⟨b, hm, hb⟩

theorem RS_step {g : ℕ} (T' : Tape (TapeSym (g+2))) (T : Tape (TapeSym g)) (a' : TapeSym (g+2))
    (a : TapeSym g) (d : Dir) (hT : ∀ i, RS (T'.nth i) (T.nth i)) (ha : RS a' a) :
    ∀ i, RS (((T'.write a').move d).nth i) (((T.write a).move d).nth i) := by
  intro i
  cases d
  · rw [Tape.move_left_nth, Tape.move_left_nth, Tape.write_nth, Tape.write_nth]
    split_ifs
    · exact ha
    · exact hT _
  · rw [Tape.move_right_nth, Tape.move_right_nth, Tape.write_nth, Tape.write_nth]
    split_ifs
    · exact ha
    · exact hT _

/-- Undoing one simulated step: the head written by the simulated machine. -/
theorem pre_head {g : ℕ} (T' : Tape (TapeSym (g+2))) (X : Tape (TapeSym g)) (w : TapeSym g)
    (d : Dir) (hX : ∀ i, RS (((T'.write (enc w)).move d).nth i) (X.nth i)) :
    (X.move (opp d)).head = w := by
  cases d
  · have h := hX 1
    rw [nth_wl, ifp (rfl : (1:ℤ) = 1)] at h
    show (X.move Dir.right).head = w
    rw [← Tape.nth_zero, Tape.move_right_nth, zero_add]
    exact RS_enc h
  · have h := hX (-1)
    rw [nth_wr, ifp (rfl : (-1:ℤ) = -1)] at h
    show (X.move Dir.left).head = w
    rw [← Tape.nth_zero, Tape.move_left_nth, zero_sub]
    exact RS_enc h

/-- Undoing one simulated step: the earlier tapes are related. -/
theorem pre_rel {g : ℕ} (T' : Tape (TapeSym (g+2))) (X : Tape (TapeSym g)) (m w : TapeSym g)
    (d : Dir) (hX : ∀ i, RS (((T'.write (enc w)).move d).nth i) (X.nth i))
    (ha : T'.head = enc m) :
    ∀ i, RS (T'.nth i) (((X.move (opp d)).write m).nth i) := by
  intro i
  rw [Tape.write_nth]
  by_cases hi : i = 0
  · subst hi
    rw [ifp (rfl : (0:ℤ) = 0), Tape.nth_zero, ha]
    left; rfl
  · rw [ifn hi]
    cases d
    · show RS (T'.nth i) ((X.move Dir.right).nth i)
      rw [Tape.move_right_nth]
      have h2 := hX (i + 1)
      rw [nth_wl, ifn (show ¬ (i + 1 = 1) by omega), show i + 1 - 1 = i by omega] at h2
      exact h2
    · show RS (T'.nth i) ((X.move Dir.left).nth i)
      rw [Tape.move_left_nth]
      have h2 := hX (i - 1)
      rw [nth_wr, ifn (show ¬ (i - 1 = -1) by omega), show i - 1 + 1 = i by omega] at h2
      exact h2

def mainS (M : NTM) (q : Fin M.states) : Fin (M.states + M.states) := Fin.castAdd M.states q
def backS (M : NTM) (q : Fin M.states) : Fin (M.states + M.states) := Fin.natAdd M.states q

theorem mainS_inj {M : NTM} {q q' : Fin M.states} (h : mainS M q = mainS M q') : q = q' := by
  simp [mainS, Fin.ext_iff] at h; exact Fin.ext h

theorem backS_inj {M : NTM} {q q' : Fin M.states} (h : backS M q = backS M q') : q = q' := by
  simp [backS, Fin.ext_iff] at h; exact Fin.ext h

theorem main_ne_back {M : NTM} (q q' : Fin M.states) : mainS M q ≠ backS M q' := by
  simp [mainS, backS, Fin.ext_iff]; omega

/-- On input `x`, run `M` but let every input `1` be read as `0` or `1`, chosen
nondeterministically the first time the cell is visited. -/
abbrev upM (M : NTM) : NTM where
  states := M.states + M.states
  extra := M.extra + 2
  start := mainS M M.start
  accepting := mainS M '' M.accepting
  trans := fun s a' => {x |
    (∃ q m p w d, s = mainS M q ∧ a' = enc m ∧ (p, w, d) ∈ M.trans q m ∧
        x = (mainS M p, enc w, d)) ∨
    (∃ q b' r, s = mainS M q ∧ a' = some (Sum.inl b') ∧ (r = true → b' = true) ∧
        x = (backS M q, enc (some (Sum.inl r)), Dir.right)) ∨
    (∃ q, s = backS M q ∧ x = (mainS M q, a', Dir.left))}

def RC (M : NTM) (c' : (upM M).Cfg) (c : M.Cfg) : Prop :=
  c'.1 = mainS M c.1 ∧ ∀ i : ℤ, RS (c'.2.nth i) (c.2.nth i)

theorem reach_trans (M : NTM) : ∀ (a b : ℕ) (x y z : M.Cfg),
    M.Reach a x y → M.Reach b y z → M.Reach (a + b) x z := by
  intro a
  induction a with
  | zero => intro b x y z h1 h2; have : x = y := h1; subst this; simpa using h2
  | succ a ih =>
    intro b x y z h1 h2
    obtain ⟨e, he, hr⟩ := h1
    rw [Nat.succ_add]
    exact ⟨e, he, ih b e y z hr h2⟩

theorem reach_zero (M : NTM) (c : M.Cfg) : M.Reach 0 c c := rfl

theorem reach_succ {M : NTM} {t : ℕ} {c e c' : M.Cfg} (h1 : M.Step c e)
    (h2 : M.Reach t e c') : M.Reach (t + 1) c c' := ⟨e, h1, h2⟩

def decodeCfg (M : NTM) (q : Fin M.states) (c' : (upM M).Cfg) : M.Cfg :=
  (q, Tape.map ⟨(dec : TapeSym (M.extra + 2) → TapeSym M.extra), rfl⟩ c'.2)

theorem map_nth {G G' : Type} [Inhabited G] [Inhabited G'] (f : PointedMap G G') (T : Tape G)
    (i : ℤ) : (T.map f).nth i = f.f (T.nth i) := by
  obtain ⟨a, L, R⟩ := T
  rcases i with (_ | n) | n
  · show (Tape.map f ⟨a, L, R⟩).nth 0 = f.f ((Tape.mk a L R).nth 0)
    simp [Tape.nth, Tape.map]
  · show ((R.map f).nth n) = f.f (R.nth n)
    rw [ListBlank.nth_map]
  · show ((L.map f).nth n) = f.f (L.nth n)
    rw [ListBlank.nth_map]

theorem RC_decode (M : NTM) (q : Fin M.states) (c' : (upM M).Cfg) (hq : c'.1 = mainS M q) :
    RC M c' (decodeCfg M q c') := by
  refine ⟨hq, fun i => ?_⟩
  simp only [decodeCfg]
  rw [map_nth]; exact RS_dec _

theorem notOrig_of_halt (M : NTM) (f' : (upM M).Cfg) (hh : ∀ x, ¬ (upM M).Step f' x)
    (q : Fin M.states) (hq : f'.1 = mainS M q) : ∀ b, f'.2.head ≠ some (Sum.inl b) := by
  intro b hb
  apply hh (backS M q, (f'.2.write (enc (some (Sum.inl b)))).move Dir.right)
  refine ⟨backS M q, enc (some (Sum.inl b)), Dir.right, ?_, rfl⟩
  right; left
  exact ⟨q, b, b, hq, hb, id, rfl⟩

/-- Backward simulation: every run of the simulator projects to a run of `M`. -/
theorem back_sim (M : NTM) : ∀ (t : ℕ) (c' e' : (upM M).Cfg), (upM M).Reach t c' e' →
    (∃ q, c'.1 = mainS M q) →
    ∃ (c : M.Cfg) (s : ℕ) (e : M.Cfg), RC M c' c ∧ M.Reach s c e ∧ t ≤ 3 * s + 2 ∧
      ((∀ b, c'.2.head ≠ some (Sum.inl b)) → t ≤ 3 * s) ∧
      ((∃ q, e'.1 = mainS M q) → RC M e' e) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro c' e' hR hm
    obtain ⟨q, hq⟩ := hm
    cases t with
    | zero =>
      have hce : c' = e' := hR
      subst hce
      exact ⟨decodeCfg M q c', 0, decodeCfg M q c', RC_decode M q c' hq, reach_zero _ _,
        by omega, fun _ => by omega, fun _ => RC_decode M q c' hq⟩
    | succ t =>
      obtain ⟨e₁, ⟨s, a, d, hmem, he₁⟩, hR'⟩ := hR
      rcases hmem with ⟨q₀, m, p, w, d₀, hs, ha, htr, hx⟩ | ⟨q₀, b', r, hs, ha, hr, hx⟩ |
          ⟨q₀, hs, hx⟩
      · -- direct step
        simp only [Prod.mk.injEq] at hx
        obtain ⟨h1, h2, h3⟩ := hx
        subst h1
        subst h2
        subst d₀
        have hq0 : q₀ = q := mainS_inj (hs.symm.trans hq)
        subst hq0
        subst he₁
        obtain ⟨c₁, s₁, e, hRC, hreach, hb1, -, hfin⟩ :=
          ih t (Nat.lt_succ_self t) _ e' hR' ⟨p, rfl⟩
        have hp : c₁.1 = p := (mainS_inj hRC.1).symm
        have hRC2 : ∀ i, RS (((c'.2.write (enc w)).move d).nth i) (c₁.2.nth i) := hRC.2
        have hw := pre_head (g := M.extra) c'.2 c₁.2 w d hRC2
        have hstep : M.Step (q₀, (c₁.2.move (opp d)).write m) c₁ := by
          refine ⟨p, w, d, htr, ?_⟩
          exact Prod.ext hp (pre_eq c₁.2 d w m hw).symm
        have hRC0 : RC M c' (q₀, (c₁.2.move (opp d)).write m) :=
          ⟨hs, pre_rel (g := M.extra) c'.2 c₁.2 m w d hRC2 ha⟩
        exact ⟨(q₀, (c₁.2.move (opp d)).write m), s₁ + 1, e, hRC0, reach_succ hstep hreach,
          by omega, fun _ => by omega, hfin⟩
      · -- resolve step
        simp only [Prod.mk.injEq] at hx
        obtain ⟨h1, h2, h3⟩ := hx
        subst h1
        subst h2
        subst h3
        have hq0 : q₀ = q := mainS_inj (hs.symm.trans hq)
        subst hq0
        have hhead : c'.2.head = some (Sum.inl b') := ha
        cases t with
        | zero =>
          have he : e₁ = e' := hR'
          subst he
          refine ⟨decodeCfg M q₀ c', 0, decodeCfg M q₀ c', RC_decode M q₀ c' hq,
            reach_zero _ _, by omega, fun h => absurd hhead (h b'), ?_⟩
          rintro ⟨q', hq'⟩
          rw [he₁] at hq'
          exact absurd hq'.symm (main_ne_back _ _)
        | succ t₂ =>
          subst he₁
          obtain ⟨e₂, ⟨s₂, a₂, d₂, hmem₂, he₂⟩, hR''⟩ := hR'
          rcases hmem₂ with ⟨q₁, _, _, _, _, hs1, _⟩ | ⟨q₁, _, _, hs1, _⟩ | ⟨q₁, hs1, hx1⟩
          · exact absurd hs1.symm (main_ne_back _ _)
          · exact absurd hs1.symm (main_ne_back _ _)
          have hq1 : q₁ = q₀ := (backS_inj hs1).symm
          simp only [Prod.mk.injEq] at hx1
          obtain ⟨h1', h2', h3'⟩ := hx1
          subst h1'
          subst h2'
          subst h3'
          have he₂' : e₂ = (mainS M q₀, c'.2.write (enc (some (Sum.inl r)))) := by
            rw [he₂, hq1]
            exact congrArg (Prod.mk (mainS M q₀)) (back_eq c'.2 _)
          obtain ⟨c, s₃, e, hRC, hreach, -, hb2, hfin⟩ :=
            ih t₂ (by omega) e₂ e' hR'' ⟨q₀, by rw [he₂']⟩
          have hb2' := hb2 (by
            intro b hb
            rw [he₂'] at hb
            exact enc_ne_inl (some (Sum.inl r)) b hb)
          have hRC0 : RC M c' c := by
            refine ⟨hq.trans ?_, fun i => ?_⟩
            · have h1 := hRC.1
              rw [he₂'] at h1
              exact h1
            · have h : RS ((c'.2.write (enc (some (Sum.inl r)))).nth i) (c.2.nth i) := by
                have h0 := hRC.2 i
                rw [he₂'] at h0
                exact h0
              rw [Tape.write_nth] at h
              by_cases hi : i = 0
              · subst hi
                rw [ifp (rfl : (0:ℤ) = 0)] at h
                have hc := RS_enc h
                rw [hc, Tape.nth_zero, hhead]
                right; exact ⟨b', r, rfl, rfl, hr⟩
              · rw [ifn hi] at h
                exact h
          exact ⟨c, s₃, e, hRC0, hreach, by omega, fun h => absurd hhead (h b'), hfin⟩
      · exact absurd (hs.symm.trans hq) (Ne.symm (main_ne_back _ _))

/-- One normalization step: resolve the head cell if it still holds an input bit. -/
theorem normalize (M : NTM) (c' : (upM M).Cfg) (c : M.Cfg) (h : RC M c' c) :
    ∃ (k : ℕ) (c'' : (upM M).Cfg), (upM M).Reach k c' c'' ∧ RC M c'' c ∧
      c''.2.head = enc c.2.head := by
  have h0 := h.2 0
  rw [Tape.nth_zero, Tape.nth_zero] at h0
  rcases h0 with h0 | ⟨b', b, hb', hb, hle⟩
  · exact ⟨0, c', reach_zero _ _, h, h0⟩
  · refine ⟨2, (mainS M c.1, c'.2.write (enc (some (Sum.inl b)))), ?_, ?_, ?_⟩
    · refine reach_succ (e := (backS M c.1, (c'.2.write (enc (some (Sum.inl b)))).move Dir.right))
        ?_ (reach_succ (e := (mainS M c.1, c'.2.write (enc (some (Sum.inl b))))) ?_
          (reach_zero _ _))
      · refine ⟨backS M c.1, enc (some (Sum.inl b)), Dir.right, ?_, rfl⟩
        right; left; exact ⟨c.1, b', b, h.1, hb', hle, rfl⟩
      · refine ⟨mainS M c.1, ((c'.2.write (enc (some (Sum.inl b)))).move Dir.right).head,
          Dir.left, ?_, ?_⟩
        · right; right; exact ⟨c.1, rfl, rfl⟩
        · exact congrArg (Prod.mk (mainS M c.1)) (back_eq c'.2 _).symm
    · refine ⟨rfl, fun i => ?_⟩
      show RS ((c'.2.write (enc (some (Sum.inl b)))).nth i) (c.2.nth i)
      rw [Tape.write_nth]
      by_cases hi : i = 0
      · subst hi
        rw [ifp (rfl : (0:ℤ) = 0), Tape.nth_zero, hb]
        left; rfl
      · rw [ifn hi]; exact h.2 i
    · show enc (some (Sum.inl b)) = enc c.2.head
      rw [hb]

/-- Forward simulation: an accepting run of `M` from a related configuration
lifts to an accepting run of the simulator. -/
theorem fwd_sim (M : NTM) : ∀ (t : ℕ) (c f : M.Cfg), M.Reach t c f →
    (∀ x, ¬ M.Step f x) → f.1 ∈ M.accepting → ∀ c' : (upM M).Cfg, RC M c' c →
    ∃ (t' : ℕ) (f' : (upM M).Cfg), (upM M).Reach t' c' f' ∧
      (∀ x, ¬ (upM M).Step f' x) ∧ f'.1 ∈ (upM M).accepting := by
  intro t
  induction t with
  | zero =>
    intro c f hR hh ha c' hc
    have hcf : c = f := hR
    subst hcf
    obtain ⟨k, c'', hk, hrc, hhead⟩ := normalize M c' c hc
    refine ⟨k, c'', hk, ?_, ⟨c.1, ha, hrc.1.symm⟩⟩
    rintro x ⟨s, a, d, hmem, -⟩
    rcases hmem with ⟨q₀, m, p, w, d₀, hs, ha', htr, -⟩ | ⟨q₀, b', r, hs, ha', -, -⟩ |
        ⟨q₀, hs, -⟩
    · have hq : q₀ = c.1 := mainS_inj (hs.symm.trans hrc.1)
      subst hq
      have hm : m = c.2.head := enc_inj (ha'.symm.trans hhead)
      subst hm
      exact hh _ ⟨p, w, d₀, htr, rfl⟩
    · rw [hhead] at ha'; exact enc_ne_inl _ _ ha'
    · exact main_ne_back _ _ (hrc.1.symm.trans hs)
  | succ t ih =>
    intro c f hR hh ha c' hc
    obtain ⟨e, ⟨p, w, d, htr, he⟩, hR'⟩ := hR
    subst he
    obtain ⟨k, c'', hk, hrc, hhead⟩ := normalize M c' c hc
    have hstep : (upM M).Step c'' (mainS M p, (c''.2.write (enc w)).move d) := by
      refine ⟨mainS M p, enc w, d, ?_, rfl⟩
      left; exact ⟨c.1, c.2.head, p, w, d, hrc.1, hhead, htr, rfl⟩
    have hre : RC M (mainS M p, (c''.2.write (enc w)).move d) (p, (c.2.write w).move d) :=
      ⟨rfl, RS_step _ _ _ _ d hrc.2 (Or.inl rfl)⟩
    obtain ⟨t', f', h1, h2, h3⟩ := ih _ f hR' hh ha _ hre
    exact ⟨k + (t' + 1), f', reach_trans _ k (t' + 1) c' c'' f' hk (reach_succ hstep h1), h2, h3⟩

def getBit {g : ℕ} : TapeSym g → Bool
  | some (Sum.inl b) => b
  | _ => false

theorem getI_lt {G : Type} [Inhabited G] (l : List G) (n : ℕ) (h : n < l.length) :
    l.getI n = l[n] :=
  List.getI_eq_getElem _ h

theorem getI_ge {G : Type} [Inhabited G] (l : List G) (n : ℕ) (h : l.length ≤ n) :
    l.getI n = default :=
  List.getI_eq_default _ h

theorem getD_lt (l : List Bool) (n : ℕ) (h : n < l.length) : l.getD n false = l[n] :=
  List.getD_eq_getElem _ _ h

theorem getD_ge (l : List Bool) (n : ℕ) (h : l.length ≤ n) : l.getD n false = false :=
  List.getD_eq_default _ _ h

theorem init_nth_nat {g : ℕ} (x : List Bool) (n : ℕ) :
    (Tape.mk₁ (x.map (fun b => (some (Sum.inl b) : TapeSym g)))).nth n =
      if h : n < x.length then some (Sum.inl x[n]) else none := by
  rw [mk1_nth_nat]
  by_cases h : n < x.length
  · rw [dif_pos h]
    have h' : n < (x.map (fun b => (some (Sum.inl b) : TapeSym g))).length := by simpa using h
    rw [getI_lt _ _ h']
    simp
  · rw [dif_neg h]
    have h' : (x.map (fun b => (some (Sum.inl b) : TapeSym g))).length ≤ n := by
      simp; omega
    rw [getI_ge _ _ h']
    try rfl

theorem init_rel_fwd (M : NTM) (x z : List Bool) (hlen : z.length = x.length)
    (hdom : ∀ i : ℕ, z.getD i false = true → x.getD i false = true) :
    RC M ((upM M).init x) (M.init z) := by
  refine ⟨rfl, fun i => ?_⟩
  simp only [NTM.init]
  rcases i with n | n
  · show RS ((Tape.mk₁ _).nth (n : ℤ)) ((Tape.mk₁ _).nth (n : ℤ))
    rw [init_nth_nat, init_nth_nat]
    by_cases h : n < x.length
    · have hz : n < z.length := by omega
      rw [dif_pos h, dif_pos hz]
      right
      refine ⟨x[n], z[n], rfl, rfl, fun hb => ?_⟩
      have := hdom n
      rw [getD_lt z n hz, getD_lt x n h] at this
      exact this hb
    · have hz : ¬ n < z.length := by omega
      rw [dif_neg h, dif_neg hz]; left; rfl
  · rw [mk1_nth_neg, mk1_nth_neg]; left; rfl

theorem init_rel_back (M : NTM) (x : List Bool) (c : M.Cfg) (h : RC M ((upM M).init x) c) :
    ∃ z : List Bool, z.length = x.length ∧
      (∀ i : ℕ, z.getD i false = true → x.getD i false = true) ∧ c = M.init z := by
  have hcell : ∀ n : ℕ, (h' : n < x.length) →
      ∃ b, c.2.nth n = some (Sum.inl b) ∧ (b = true → x[n] = true) := by
    intro n hn
    have := h.2 n
    simp only [NTM.init] at this
    rw [init_nth_nat, dif_pos hn] at this
    exact RS_orig this
  obtain ⟨z, hzdef⟩ : ∃ z : List Bool,
      z = List.ofFn (fun i : Fin x.length => getBit (c.2.nth (i : ℕ))) := ⟨_, rfl⟩
  have hzlen : z.length = x.length := by rw [hzdef]; simp
  have hzget : ∀ (n : ℕ) (hn : n < z.length), z[n] = getBit (c.2.nth n) := by
    intro n hn
    subst hzdef
    simp [List.getElem_ofFn]
  refine ⟨z, hzlen, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < x.length
    · have hz' : i < z.length := by rw [hzlen]; exact hlt
      rw [getD_lt z i hz', hzget i hz'] at hi
      rw [getD_lt x i hlt]
      obtain ⟨b, hb, hbx⟩ := hcell i hlt
      rw [hb] at hi
      exact hbx hi
    · rw [getD_ge z i (by rw [hzlen]; omega)] at hi
      exact absurd hi (by simp)
  · refine Prod.ext ?_ ?_
    · have h1 : mainS M M.start = mainS M c.1 := h.1
      exact (mainS_inj h1).symm
    · apply tapeExt; intro i
      simp only [NTM.init]
      rcases i with n | n
      · show c.2.nth (n : ℤ) = (Tape.mk₁ _).nth (n : ℤ)
        rw [init_nth_nat]
        by_cases hn : n < x.length
        · have hn' : n < z.length := by rw [hzlen]; exact hn
          rw [dif_pos hn']
          obtain ⟨b, hb, -⟩ := hcell n hn
          (rw [hzget n hn', hb]) <;> rfl
        · have hn' : ¬ n < z.length := by rw [hzlen]; exact hn
          rw [dif_neg hn']
          have := h.2 n
          simp only [NTM.init] at this
          rw [init_nth_nat, dif_neg hn] at this
          exact RS_none this
      · rw [mk1_nth_neg]
        have := h.2 (Int.negSucc n)
        simp only [NTM.init] at this
        rw [mk1_nth_neg] at this
        exact RS_none this

theorem halt_back (M : NTM) (f' : (upM M).Cfg) (e : M.Cfg)
    (hh : ∀ x, ¬ (upM M).Step f' x) (hrc : RC M f' e) : ∀ x, ¬ M.Step e x := by
  have hno := notOrig_of_halt M f' hh e.1 hrc.1
  have h0 := hrc.2 0
  rw [Tape.nth_zero, Tape.nth_zero] at h0
  have hhead : f'.2.head = enc e.2.head := by
    rcases h0 with h0 | ⟨b', b, hb', -, -⟩
    · exact h0
    · exact absurd hb' (hno b')
  rintro x ⟨p, w, d, htr, -⟩
  apply hh (mainS M p, (f'.2.write (enc w)).move d)
  refine ⟨mainS M p, enc w, d, ?_, rfl⟩
  left; exact ⟨e.1, e.2.head, p, w, d, hrc.1, hhead, htr, rfl⟩

theorem expo_le (n k : ℕ) : n ^ k + k + 2 ≤ n ^ (k + 3) + (k + 3) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : (0:ℕ) ^ k ≤ 1 := by
      rcases k with _ | k
      · simp
      · simp
    have hg : (0:ℕ) ^ (k + 3) = 0 := zero_pow (by omega)
    rw [hg]
    omega
  · have : n ^ k ≤ n ^ (k + 3) := Nat.pow_le_pow_right hn (by omega)
    omega

theorem bound_arith (n k s t : ℕ) (hs : s ≤ 2 ^ (n ^ k + k)) (ht : t ≤ 3 * s + 2) :
    t ≤ 2 ^ (n ^ (k + 3) + (k + 3)) := by
  have ha : 1 ≤ n ^ k + k := by
    rcases k with _ | k
    · simp
    · omega
  have h2 : 2 ≤ 2 ^ (n ^ k + k) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n ^ k + k) := Nat.pow_le_pow_right (by norm_num) ha
  have h1 : t ≤ 2 ^ (n ^ k + k + 2) := by
    rw [pow_add]
    have h4 : (2:ℕ) ^ 2 = 4 := by norm_num
    rw [h4]
    omega
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) (expo_le n k))

theorem up_NEXP {L : Set (List Bool)} (hL : InNEXP L) : InNEXP (UpClosure L) := by
  obtain ⟨M, k, hM⟩ := hL
  refine ⟨upM M, k + 3, fun x => ⟨?_, ?_⟩⟩
  · intro t c hR
    obtain ⟨c₀, s, e, hrc, hreach, hb, -, -⟩ := back_sim M t _ c hR ⟨M.start, rfl⟩
    obtain ⟨z, hlen, -, rfl⟩ := init_rel_back M x c₀ hrc
    have := (hM z).1 s e hreach
    rw [hlen] at this
    exact bound_arith _ _ _ _ this hb
  · constructor
    · rintro ⟨z, hz, hlen, hdom⟩
      obtain ⟨t, f, hR, hh, ha⟩ := ((hM z).2).mp hz
      exact fwd_sim M t _ f hR hh ha _ (init_rel_fwd M x z hlen hdom)
    · rintro ⟨t, f', hR, hh, ha⟩
      obtain ⟨q, hq, hfq⟩ := ha
      obtain ⟨c₀, s, e, hrc, hreach, -, -, hfin⟩ := back_sim M t _ f' hR ⟨M.start, rfl⟩
      have hrcf := hfin ⟨q, hfq.symm⟩
      obtain ⟨z, hlen, hdom, rfl⟩ := init_rel_back M x c₀ hrc
      have hacc : e.1 ∈ M.accepting := by
        have := mainS_inj (hfq.trans hrcf.1); rw [← this]; exact hq
      have hz : z ∈ L := ((hM z).2).mpr ⟨s, e, hreach, halt_back M f' e hh hrcf, hacc⟩
      exact ⟨z, hz, hlen, hdom⟩

theorem main : Hypothesis → Result := by
  intro H L hL
  exact H _ (up_NEXP hL)
