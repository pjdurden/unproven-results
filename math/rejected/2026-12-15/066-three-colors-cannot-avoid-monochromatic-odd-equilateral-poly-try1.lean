-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- `p 0, p 1, ..., p (n-1)` are the distinct vertices of a closed polygon with an odd
number `n ≥ 3` of sides, all of length `d`. The polygon may cross itself. -/
def IsOddEquilateral (d : ℝ) (n : ℕ) (p : ℕ → Plane) : Prop :=
  Odd n ∧ 3 ≤ n ∧ p n = p 0 ∧
    (∀ i : ℕ, i < n → dist (p i) (p (i + 1)) = d) ∧
    (∀ i j : ℕ, i < n → j < n → p i = p j → i = j)

/-- For every coloring of the plane with three colors and every length `d > 0`, there is
an equilateral polygon of side `d` with an odd number of distinct vertices, all of the
same color. -/
def Result : Prop :=
  ∀ c : Plane → Fin 3, ∀ d : ℝ, 0 < d →
    ∃ (n : ℕ) (p : ℕ → Plane), IsOddEquilateral d n p ∧
      ∀ i : ℕ, i < n → c (p i) = c (p 0)

-- @@ Proof
/-- Walks of a given length for a relation. -/
inductive StepWalk {V : Type} (R : V → V → Prop) : ℕ → V → V → Prop
  | nil (x : V) : StepWalk R 0 x x
  | cons (n : ℕ) (x y z : V) (h : R x y) (w : StepWalk R n y z) : StepWalk R (n + 1) x z

theorem walk_cast {V : Type} {R : V → V → Prop} {m n : ℕ} {x y : V}
    (h : m = n) (w : StepWalk R m x y) : StepWalk R n x y := by
  subst h
  exact w

theorem walk_append {V : Type} {R : V → V → Prop} {m : ℕ} {x y : V}
    (h : StepWalk R m x y) :
    ∀ (n : ℕ) (z : V), StepWalk R n y z → StepWalk R (m + n) x z := by
  induction h with
  | nil x =>
    intro n z k
    exact walk_cast (by omega) k
  | cons m x y t hxy w ih =>
    intro n z k
    exact walk_cast (by omega) (StepWalk.cons _ _ _ _ hxy (ih n z k))

theorem walk_rev {V : Type} {R : V → V → Prop} (hs : ∀ a b, R a b → R b a)
    {n : ℕ} {x y : V} (h : StepWalk R n x y) : StepWalk R n y x := by
  induction h with
  | nil x => exact StepWalk.nil x
  | cons m x y t hxy w ih =>
    exact walk_append ih 1 x (StepWalk.cons 0 y x x (hs _ _ hxy) (StepWalk.nil x))

theorem walk_seq {V : Type} {R : V → V → Prop} {n : ℕ} {x y : V}
    (h : StepWalk R n x y) :
    ∃ p : ℕ → V, p 0 = x ∧ p n = y ∧ ∀ i : ℕ, i < n → R (p i) (p (i + 1)) := by
  induction h with
  | nil x => exact ⟨fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons m x y t hxy w ih =>
    obtain ⟨p, h0, hn, hs⟩ := ih
    refine ⟨fun i => match i with
      | 0 => x
      | k + 1 => p k, rfl, hn, ?_⟩
    intro i hi
    cases i with
    | zero =>
      show R x (p 0)
      rw [h0]
      exact hxy
    | succ k =>
      show R (p k) (p (k + 1))
      exact hs k (by omega)

theorem seq_walk {V : Type} {R : V → V → Prop} (p : ℕ → V) (a : ℕ) :
    ∀ k : ℕ, (∀ i : ℕ, a ≤ i → i < a + k → R (p i) (p (i + 1))) →
      StepWalk R k (p a) (p (a + k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact StepWalk.nil (p a)
  | succ k ih =>
    intro hs
    have w1 : StepWalk R k (p a) (p (a + k)) :=
      ih (fun i h1 h2 => hs i h1 (by omega))
    have st : R (p (a + k)) (p (a + k + 1)) := hs (a + k) (by omega) (by omega)
    exact walk_append w1 1 (p (a + k + 1))
      (StepWalk.cons 0 _ _ _ st (StepWalk.nil _))

/-- A shortest odd closed walk has distinct vertices. -/
theorem exists_simple {V : Type} {R : V → V → Prop} {n0 : ℕ} {x0 : V}
    (hodd : Odd n0) (w0 : StepWalk R n0 x0 x0) :
    ∃ (n : ℕ) (p : ℕ → V), Odd n ∧ p n = p 0 ∧
      (∀ i : ℕ, i < n → R (p i) (p (i + 1))) ∧
      (∀ i j : ℕ, i < n → j < n → p i = p j → i = j) := by
  have hex : ∃ n : ℕ, Odd n ∧ ∃ x, StepWalk R n x x := ⟨n0, hodd, x0, w0⟩
  obtain ⟨n, hno, y, wy, hmin⟩ : ∃ n : ℕ, Odd n ∧ ∃ y, StepWalk R n y y ∧
      ∀ m : ℕ, Odd m → ∀ z, StepWalk R m z z → n ≤ m := by
    classical
    obtain ⟨h1, y, wy⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex, h1, y, wy, fun m hm z hz => Nat.find_min' hex ⟨hm, z, hz⟩⟩
  obtain ⟨p, h0, hn, hs⟩ := walk_seq wy
  have key : ∀ i j : ℕ, i < j → j < n → p i = p j → False := by
    intro i j hij hj hp
    have w1 : StepWalk R (j - i) (p i) (p (i + (j - i))) :=
      seq_walk p i (j - i) (fun k _ h2 => hs k (by omega))
    have e1 : i + (j - i) = j := by omega
    rw [e1, ← hp] at w1
    have w2 : StepWalk R i (p 0) (p (0 + i)) :=
      seq_walk p 0 i (fun k _ h2 => hs k (by omega))
    rw [Nat.zero_add] at w2
    have w3 : StepWalk R (n - j) (p j) (p (j + (n - j))) :=
      seq_walk p j (n - j) (fun k _ h2 => hs k (by omega))
    have e3 : j + (n - j) = n := by omega
    rw [e3, hn, ← h0, ← hp] at w3
    have w4 : StepWalk R (i + (n - j)) (p 0) (p 0) := walk_append w2 _ _ w3
    rcases Nat.even_or_odd (j - i) with he | ho
    · have hodd2 : Odd (i + (n - j)) := by
        obtain ⟨a, ha⟩ := he
        obtain ⟨b, hb⟩ := hno
        exact ⟨b - a, by omega⟩
      have hle := hmin _ hodd2 _ w4
      omega
    · have hle := hmin _ ho _ w1
      omega
  refine ⟨n, p, hno, hn.trans h0.symm, hs, ?_⟩
  intro i j hi hj hp
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj hp).elim
  · exact h
  · exact (key j i h hi hp.symm).elim

/-- A symmetric relation without odd closed walks has a proper 2-labelling. -/
theorem two_color {V : Type} [Nonempty V] {R : V → V → Prop}
    (hs : ∀ a b, R a b → R b a)
    (hno : ∀ (n : ℕ) (x : V), Odd n → ¬ StepWalk R n x x) :
    ∃ f : V → Bool, ∀ x y, R x y → f x ≠ f y := by
  classical
  obtain ⟨r, hr, hrr⟩ : ∃ r : V → V, (∀ x, ∃ n : ℕ, StepWalk R n (r x) x) ∧
      ∀ x y, R x y → r x = r y := by
    refine ⟨fun x => Classical.epsilon (fun z => ∃ n : ℕ, StepWalk R n z x), ?_, ?_⟩
    · intro x
      exact Classical.epsilon_spec (p := fun z => ∃ n : ℕ, StepWalk R n z x)
        ⟨x, 0, StepWalk.nil x⟩
    · intro x y hxy
      have hfun : (fun z => ∃ n : ℕ, StepWalk R n z x)
          = (fun z => ∃ n : ℕ, StepWalk R n z y) := by
        funext z
        apply propext
        constructor
        · rintro ⟨n, h⟩
          exact ⟨n + 1, walk_append h 1 y (StepWalk.cons 0 x y y hxy (StepWalk.nil y))⟩
        · rintro ⟨n, h⟩
          exact ⟨n + 1, walk_append h 1 x
            (StepWalk.cons 0 y x x (hs _ _ hxy) (StepWalk.nil x))⟩
      exact congrArg (fun q : V → Prop => Classical.epsilon q) hfun
  refine ⟨fun x => decide (∃ n : ℕ, Odd n ∧ StepWalk R n (r x) x), ?_⟩
  intro x y hxy hf
  have hiff : (∃ n : ℕ, Odd n ∧ StepWalk R n (r x) x) ↔
      (∃ n : ℕ, Odd n ∧ StepWalk R n (r y) y) := decide_eq_decide.mp hf
  rw [hrr x y hxy] at hiff
  have close : ∀ a b : ℕ, StepWalk R a (r y) x → StepWalk R b (r y) y →
      ¬ Odd (a + 1 + b) := fun a b h k ho =>
    hno _ _ ho (walk_append
      (walk_append h 1 y (StepWalk.cons 0 x y y hxy (StepWalk.nil y))) b _ (walk_rev hs k))
  obtain ⟨a, ha⟩ := hr x
  rw [hrr x y hxy] at ha
  obtain ⟨b, hb⟩ := hr y
  by_cases hx : ∃ n : ℕ, Odd n ∧ StepWalk R n (r y) x
  · obtain ⟨k, hk, wk⟩ := hiff.mp hx
    obtain ⟨m, hm, wm⟩ := hx
    apply close m k wm wk
    obtain ⟨u, hu⟩ := hm
    obtain ⟨v, hv⟩ := hk
    exact ⟨u + v + 1, by omega⟩
  · have hy : ¬ ∃ n : ℕ, Odd n ∧ StepWalk R n (r y) y := fun h => hx (hiff.mpr h)
    have ea : Even a := by
      rcases Nat.even_or_odd a with h | h
      · exact h
      · exact (hx ⟨a, h, ha⟩).elim
    have eb : Even b := by
      rcases Nat.even_or_odd b with h | h
      · exact h
      · exact (hy ⟨b, h, hb⟩).elim
    apply close a b ha hb
    obtain ⟨u, hu⟩ := ea
    obtain ⟨v, hv⟩ := eb
    exact ⟨u + v, by omega⟩

/-- Six colors are the same as a color out of three together with a binary label. -/
def sixEquiv : (Fin 3 × Bool) ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by first | rfl | simp | decide)

/-- Two points of the same color at distance `d`. -/
def MonoStep (c : Plane → Fin 3) (d : ℝ) (x y : Plane) : Prop :=
  dist x y = d ∧ c x = c y

theorem main : Hypothesis → Result := by
  intro H c d hd
  have hs : ∀ a b, MonoStep c d a b → MonoStep c d b a := by
    intro a b h
    exact ⟨(dist_comm b a).trans h.1, h.2.symm⟩
  have hex : ∃ (n : ℕ) (x : Plane), Odd n ∧ StepWalk (MonoStep c d) n x x := by
    by_contra hcon
    have hno : ∀ (n : ℕ) (x : Plane), Odd n → ¬ StepWalk (MonoStep c d) n x x :=
      fun n x ho hw => hcon ⟨n, x, ho, hw⟩
    haveI : Nonempty Plane := ⟨0⟩
    obtain ⟨f, hf⟩ := two_color hs hno
    obtain ⟨x, y, hxy, he⟩ := H (fun x => sixEquiv (c (d • x), f (d • x)))
    have he' : (c (d • x), f (d • x)) = (c (d • y), f (d • y)) := sixEquiv.injective he
    have h1 : c (d • x) = c (d • y) := congrArg Prod.fst he'
    have h2 : f (d • x) = f (d • y) := congrArg Prod.snd he'
    have hdist : dist (d • x) (d • y) = d := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le,
        ← dist_eq_norm, hxy, mul_one]
    exact hf _ _ ⟨hdist, h1⟩ h2
  obtain ⟨n0, x0, ho, hw⟩ := hex
  obtain ⟨n, p, hn, hcl, hst, hinj⟩ := exists_simple ho hw
  have hcol : ∀ i : ℕ, i ≤ n → c (p i) = c (p 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      rfl
    | succ i ih =>
      intro hi
      exact (hst i (by omega)).2.symm.trans (ih (by omega))
  have h3 : 3 ≤ n := by
    obtain ⟨k, hk⟩ := hn
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      have hn1 : n = 1 := by omega
      have hd1 : dist (p 0) (p 1) = d := (hst 0 (by omega)).1
      rw [hn1] at hcl
      rw [hcl, dist_self] at hd1
      linarith
    · omega
  exact ⟨n, p, ⟨hn, h3, hcl, fun i hi => (hst i hi).1, hinj⟩, fun i hi => hcol i hi.le⟩

theorem bool_flip : ∀ a b : Bool, a ≠ b → a = !b := by decide

theorem bool_ne_not : ∀ a : Bool, a ≠ !a := by decide

theorem reverse : Result → Hypothesis := by
  intro H c
  by_contra hcon
  have hne : ∀ x y : Plane, dist x y = 1 → c x ≠ c y :=
    fun x y h he => hcon ⟨x, y, h, he⟩
  obtain ⟨n, p, ⟨hn, _, hcl, hst, _⟩, hcol⟩ :=
    H (fun x => (sixEquiv.symm (c x)).1) 1 one_pos
  have hcol' : ∀ i : ℕ, i ≤ n →
      (sixEquiv.symm (c (p i))).1 = (sixEquiv.symm (c (p 0))).1 := by
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · exact hcol i h
    · have hin : i = n := by omega
      rw [hin, hcl]
  have hflip : ∀ i : ℕ, i < n →
      (sixEquiv.symm (c (p (i + 1)))).2 = !(sixEquiv.symm (c (p i))).2 := by
    intro i hi
    have h1 : (sixEquiv.symm (c (p (i + 1)))).1 = (sixEquiv.symm (c (p i))).1 :=
      (hcol' (i + 1) (by omega)).trans (hcol' i (by omega)).symm
    apply bool_flip
    intro h
    have h3 : sixEquiv.symm (c (p (i + 1))) = sixEquiv.symm (c (p i)) := Prod.ext h1 h
    exact hne _ _ (hst i hi) (sixEquiv.symm.injective h3.symm)
  have hpar : ∀ k : ℕ, 2 * k ≤ n →
      (sixEquiv.symm (c (p (2 * k)))).2 = (sixEquiv.symm (c (p 0))).2 := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      have e1 := hflip (2 * k) (by omega)
      have e2 := hflip (2 * k + 1) (by omega)
      have e3 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [e3, e2, e1, Bool.not_not]
      exact ih (by omega)
  obtain ⟨k, hk⟩ := hn
  have e := hflip (2 * k) (by omega)
  rw [← hk, hcl, hpar k (by omega)] at e
  exact bool_ne_not _ e
