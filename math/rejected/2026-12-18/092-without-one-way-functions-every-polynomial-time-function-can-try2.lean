-- @@ Hyp
/-- Encode a tuple of bit strings over the alphabet `Option Bool`, where `none`
terminates each component. -/
def encodeTuple (l : List (List Bool)) : List (Option Bool) :=
  l.flatMap (fun w => w.map some ++ [none])

/-- A function from tuples of bit strings to bit strings is computable by a
(multi-stack) Turing machine in time polynomial in the total input length. -/
def PolyTime (f : List (List Bool) → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encodeTuple (id : List Bool → List Bool) f)

/-- The string `1^n`. -/
def unary (n : ℕ) : List Bool := List.replicate n true

/-- Probability that a uniformly random bit string of length `m` satisfies `P`. -/
def prob (m : ℕ) (P : List Bool → Prop) : ℝ :=
  (Nat.card {r : Fin m → Bool // P (List.ofFn r)} : ℝ) / 2 ^ m

/-- The class NP, through polynomial-time verifiers. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : List (List Bool) → List Bool) (p : Polynomial ℕ), PolyTime V ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V [x, w] = [true]

/-- The correct one-bit answer to the question `x ∈ L`. -/
def answer (L : Set (List Bool)) (x : List Bool) : List Bool :=
  [@decide (x ∈ L) (Classical.propDecidable _)]

/-- The distributional problem `(L, D)`, where `D n` is the distribution of
`S (1^n; s)` for uniform `s` of length `m n`, is in AvgBPP: it has a randomized errorless
heuristic scheme. On `x`, `1^n`, `1^k` (failure parameter `1/k`) and random coins, the
algorithm outputs an answer bit, or the empty string meaning "don't know".
On every `x` in the support it gives a wrong output with probability at most `1/4`, and
the fraction of `x` where it says "don't know" with probability at least `1/4`
is at most `1/k`. -/
def InAvgBPP (L : Set (List Bool)) (S : List (List Bool) → List Bool)
    (m : Polynomial ℕ) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
    ∀ n k : ℕ, 1 ≤ k →
      (∀ s : List Bool, s.length = m.eval n →
        prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s]) ∧
          A [S [unary n, s], unary n, unary k, r] ≠ []) ≤ 1 / 4) ∧
      prob (m.eval n) (fun s =>
        (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] = [])) ≤ 1 / (k : ℝ)

/-- Some NP problem with some polynomial-time samplable input distribution is hard on
average for randomized polynomial-time algorithms. -/
def NPHardOnAverage : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧ ¬ InAvgBPP L S m

/-- `f` is a (strong) one-way function: it is polynomial-time computable, and every
probabilistic polynomial-time inverter, given `1^n` and `f x` for uniform `x` of length `n`,
finds a preimage with probability smaller than every inverse polynomial,
for all large `n`. The random string `z` consists of `x` followed by the inverter's coins. -/
def IsOneWay (f : List Bool → List Bool) : Prop :=
  (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) ∧
  ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
    ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
      prob (n + q.eval n) (fun z =>
        f (A [unary n, f (z.take n), z.drop n]) = f (z.take n)) < 1 / (n : ℝ) ^ c

/-- Pessiland: NP is hard on average, yet one-way functions do not exist. -/
def Hypothesis : Prop :=
  NPHardOnAverage ∧ ¬ ∃ f : List Bool → List Bool, IsOneWay f

-- @@ Stmt
/-- `f` can be inverted, for infinitely many input lengths `n`, by a fixed deterministic
polynomial-time procedure using an advice string of polynomial length that depends only
on `n`, on at least a `1/n^c` fraction of the inputs of length `n`. -/
def AdviceInvertible (f : List Bool → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ a : List Bool, a.length = q.eval n ∧
      1 / (n : ℝ) ^ c ≤ prob n (fun x => f (A [unary n, f x, a]) = f x)

/-- Every polynomial-time computable function is infinitely often invertible with
noticeable success by a deterministic polynomial-time algorithm with advice. -/
def Result : Prop :=
  ∀ G : List (List Bool) → List Bool, PolyTime G → AdviceInvertible (fun x => G [x])

-- @@ Proof
/-- Splitting a string of length `n + q` into its first `n` and last `q` bits. -/
def splitEquiv (n q : ℕ) : (Fin q → Bool) × (Fin n → Bool) ≃ (Fin (n + q) → Bool) where
  toFun p := Fin.append p.2 p.1
  invFun z := (fun i => z (Fin.natAdd n i), fun i => z (Fin.castAdd q i))
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp [Fin.append_left, Fin.append_right]
  right_inv z := Fin.append_castAdd_natAdd

lemma take_drop_length_append (l₁ l₂ : List Bool) :
    (l₁ ++ l₂).take l₁.length = l₁ ∧ (l₁ ++ l₂).drop l₁.length = l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

lemma take_drop_append (n q : ℕ) (x : Fin n → Bool) (b : Fin q → Bool) :
    (List.ofFn (Fin.append x b)).take n = List.ofFn x ∧
    (List.ofFn (Fin.append x b)).drop n = List.ofFn b := by
  have h := take_drop_length_append (List.ofFn x) (List.ofFn b)
  rw [List.length_ofFn] at h
  rw [List.ofFn_fin_append]
  exact h

lemma card_split (n q : ℕ) (P : List Bool → List Bool → Prop) :
    Nat.card {z : Fin (n + q) → Bool // P ((List.ofFn z).take n) ((List.ofFn z).drop n)} =
      ∑ b : Fin q → Bool, Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn b)} := by
  have e1 : {p : (Fin q → Bool) × (Fin n → Bool) // P (List.ofFn p.2) (List.ofFn p.1)} ≃
      {z : Fin (n + q) → Bool // P ((List.ofFn z).take n) ((List.ofFn z).drop n)} :=
    (splitEquiv n q).subtypeEquiv (fun p => by
      obtain ⟨h1, h2⟩ := take_drop_append n q p.2 p.1
      show _ ↔ P ((List.ofFn (Fin.append p.2 p.1)).take n)
        ((List.ofFn (Fin.append p.2 p.1)).drop n)
      rw [h1, h2])
  have e2 : {p : (Fin q → Bool) × (Fin n → Bool) // P (List.ofFn p.2) (List.ofFn p.1)} ≃
      Σ b : Fin q → Bool, {x : Fin n → Bool // P (List.ofFn x) (List.ofFn b)} :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun s => rfl }
  calc Nat.card {z : Fin (n + q) → Bool // P ((List.ofFn z).take n) ((List.ofFn z).drop n)}
      = Nat.card {p : (Fin q → Bool) × (Fin n → Bool) //
          P (List.ofFn p.2) (List.ofFn p.1)} := (Nat.card_congr e1).symm
    _ = Nat.card (Σ b : Fin q → Bool, {x : Fin n → Bool // P (List.ofFn x) (List.ofFn b)}) :=
        Nat.card_congr e2
    _ = ∑ b : Fin q → Bool, Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn b)} := by
        first
          | exact Nat.card_sigma
          | (classical
             rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
             simp [Nat.card_eq_fintype_card])

lemma exists_good_advice (n q : ℕ) (P : List Bool → List Bool → Prop) (ε : ℝ)
    (h : ε ≤ prob (n + q) (fun z => P (z.take n) (z.drop n))) :
    ∃ a : List Bool, a.length = q ∧ ε ≤ prob n (fun x => P x a) := by
  by_contra hne
  push_neg at hne
  have hb : ∀ b : Fin q → Bool,
      (Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn b)} : ℝ) < ε * 2 ^ n := by
    intro b
    have := hne (List.ofFn b) (by simp)
    simp only [prob] at this
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)] at this
    exact this
  have hsum : (Nat.card {z : Fin (n + q) → Bool //
      P ((List.ofFn z).take n) ((List.ofFn z).drop n)} : ℝ) < ε * 2 ^ (n + q) := by
    rw [card_split, Nat.cast_sum]
    calc ∑ b : Fin q → Bool,
          (Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn b)} : ℝ)
        < ∑ _b : Fin q → Bool, ε * 2 ^ n :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ => hb b)
      _ = ε * 2 ^ (n + q) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hc : (Fintype.card (Fin q → Bool) : ℝ) = 2 ^ q := by
          first
            | (rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num)
            | simp
            | simp [Fintype.card_fun]
        rw [hc, pow_add]
        ring
  simp only [prob] at h
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n + q))] at h
  linarith

theorem main : Hypothesis → Result := by
  rintro ⟨-, hno⟩ G hG
  have key : ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
          G [A [unary n, G [z.take n], z.drop n]] = G [z.take n]) := by
    by_contra hk
    apply hno
    refine ⟨fun x => G [x], ⟨G, hG, fun x => rfl⟩, ?_⟩
    intro A q hA c
    by_contra hN
    apply hk
    refine ⟨A, q, c, hA, fun N => ?_⟩
    by_contra hn
    apply hN
    refine ⟨N, fun n hNn h1n => ?_⟩
    by_contra hlt
    apply hn
    exact ⟨n, hNn, h1n, not_lt.mp hlt⟩
  obtain ⟨A, q, c, hA, hc⟩ := key
  refine ⟨A, q, c, hA, fun N => ?_⟩
  obtain ⟨n, hNn, h1n, hp⟩ := hc N
  obtain ⟨a, ha, hpa⟩ := exists_good_advice n (q.eval n)
    (fun x r => G [A [unary n, G [x], r]] = G [x]) _ hp
  exact ⟨n, hNn, h1n, a, ha, hpa⟩
