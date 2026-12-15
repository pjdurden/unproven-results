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
/-- The configurations the machine can reach on input `x`. -/
def NTM.Visits (M : NTM) (x : List Bool) (c : M.Cfg) : Prop :=
  ∃ t : ℕ, M.Reach t (M.init x) c

/-- No reachable configuration lies on a computation cycle of positive length. -/
def NTM.LoopFree (M : NTM) (x : List Bool) : Prop :=
  ∀ (t : ℕ) (c : M.Cfg), M.Visits x c → M.Reach t c c → t = 0

/-- On inputs of length `n`, all reachable configurations fit in a finite set of
size at most `2 ^ (n ^ k + k)`: an exponential configuration space, i.e. the
machine works in polynomial space. No bound on the running time is imposed. -/
def NTM.ExpConfigs (M : NTM) (k : ℕ) : Prop :=
  ∀ x : List Bool, ∃ S : Finset M.Cfg,
    S.card ≤ 2 ^ (x.length ^ k + k) ∧ ∀ c : M.Cfg, M.Visits x c → c ∈ S

/-- Languages accepted by loop-free nondeterministic machines whose reachable
configuration space is only exponentially large. -/
def InConfigExp (L : Set (List Bool)) : Prop :=
  ∃ (M : NTM) (k : ℕ), M.ExpConfigs k ∧
    ∀ x : List Bool, M.LoopFree x ∧ (x ∈ L ↔ M.Accepts x)

/-- Every language accepted by a loop-free nondeterministic machine with an
exponential configuration space has polynomial-size, constant-depth threshold
circuits. -/
def Result : Prop := ∀ L : Set (List Bool), InConfigExp L → InTC0 L

-- @@ Proof
/-- Any `t`-step computation can be laid out as an explicit path. -/
lemma path_fn {M : NTM} : ∀ (t : ℕ) (c c' : M.Cfg), M.Reach t c c' →
    ∃ f : ℕ → M.Cfg, f 0 = c ∧ f t = c' ∧ ∀ i, i < t → M.Step (f i) (f (i + 1)) := by
  intro t
  induction t with
  | zero =>
    intro c c' h
    refine ⟨fun _ => c, rfl, ?_, ?_⟩
    · show c = c'
      exact h
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ t ih =>
    intro c c' h
    have h' : ∃ e : M.Cfg, M.Step c e ∧ M.Reach t e c' := h
    obtain ⟨e, hce, her⟩ := h'
    obtain ⟨g, hg0, hgt, hgs⟩ := ih e c' her
    refine ⟨fun i => if i = 0 then c else g (i - 1), by simp, ?_, ?_⟩
    · simp [hgt]
    · intro i hi
      cases i with
      | zero => simpa [hg0] using hce
      | succ j =>
        have hj : j < t := Nat.lt_of_succ_lt_succ hi
        simpa using hgs j hj

/-- Along a path, any stretch of `m` consecutive steps is an `m`-step computation. -/
lemma reach_of_path {M : NTM} {f : ℕ → M.Cfg} {t : ℕ}
    (hs : ∀ i, i < t → M.Step (f i) (f (i + 1))) :
    ∀ (m i : ℕ), i + m ≤ t → M.Reach m (f i) (f (i + m)) := by
  intro m
  induction m with
  | zero =>
    intro i _
    show f i = f (i + 0)
    simp
  | succ m ih =>
    intro i hi
    show ∃ e : M.Cfg, M.Step (f i) e ∧ M.Reach m e (f (i + (m + 1)))
    refine ⟨f (i + 1), hs i (by omega), ?_⟩
    have hres := ih (i + 1) (by omega)
    have hEq : i + 1 + m = i + (m + 1) := by omega
    rwa [hEq] at hres

/-- A loop-free machine with an exponential configuration space is an
exponential-time machine: the pigeonhole principle turns the space bound into a
bound on the length of every computation path. -/
lemma nexp_of_configExp {L : Set (List Bool)} (h : InConfigExp L) : InNEXP L := by
  obtain ⟨M, k, hspace, hM⟩ := h
  refine ⟨M, k, ?_⟩
  intro x
  obtain ⟨S, hScard, hSmem⟩ := hspace x
  obtain ⟨hloop, hacc⟩ := hM x
  refine ⟨?_, hacc⟩
  intro t c hreach
  by_contra hcon
  have hlt : 2 ^ (x.length ^ k + k) < t := Nat.not_le.mp hcon
  obtain ⟨f, hf0, hft, hfs⟩ := path_fn t (M.init x) c hreach
  have hvis : ∀ a : ℕ, a ≤ t → M.Visits x (f a) := by
    intro a ha
    exact ⟨a, by simpa [hf0] using reach_of_path hfs a 0 (by omega)⟩
  have key : ∀ a b : ℕ, a < b → b ≤ t → f a = f b → False := by
    intro a b hab hbt hEq
    have hr : M.Reach (b - a) (f a) (f (a + (b - a))) :=
      reach_of_path hfs (b - a) a (by omega)
    have hab' : a + (b - a) = b := by omega
    rw [hab', ← hEq] at hr
    have hzero := hloop (b - a) (f a) (hvis a (by omega)) hr
    omega
  have hmaps : ∀ i ∈ Finset.range (t + 1), f i ∈ S := by
    intro i hi
    have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact hSmem _ (hvis i hi')
  have hcard : S.card < (Finset.range (t + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt hScard hlt)
  obtain ⟨i, hi, j, hj, hij, hfij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases Nat.lt_or_ge i j with hlt' | hge'
  · exact key i j hlt' hj' hfij
  · exact key j i (lt_of_le_of_ne hge' (Ne.symm hij)) hi' hfij.symm

theorem main : Hypothesis → Result := by
  intro h L hL
  exact h L (nexp_of_configExp hL)
