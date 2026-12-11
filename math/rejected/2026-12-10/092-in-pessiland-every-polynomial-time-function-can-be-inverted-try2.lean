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
/-- Every polynomial-time function admits, for infinitely many lengths `n`, a fixed coin
string `r` of length `q n` that makes a single polynomial-time inverter succeed on at least
a `1 / n ^ c` fraction of all inputs of length `n`. -/
def Result : Prop :=
  ∀ F : List (List Bool) → List Bool, PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
      ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        ∃ r : List Bool, r.length = q.eval n ∧
          1 / (n : ℝ) ^ c ≤ prob n (fun x => F [A [unary n, F [x], r]] = F [x])

-- @@ Proof
def appEquiv (n m : ℕ) : (Fin n → Bool) × (Fin m → Bool) ≃ (Fin (n + m) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd m i), fun j => z (Fin.natAdd n j))
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp [Fin.append_left, Fin.append_right]
  right_inv z := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma take_app (l₁ l₂ : List Bool) : (l₁ ++ l₂).take l₁.length = l₁ := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih]

lemma drop_app (l₁ l₂ : List Bool) : (l₁ ++ l₂).drop l₁.length = l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih]

lemma take_ofFn_append {n : ℕ} (a : Fin n → Bool) (l : List Bool) :
    (List.ofFn a ++ l).take n = List.ofFn a := by
  have h := take_app (List.ofFn a) l
  rw [List.length_ofFn] at h
  exact h

lemma drop_ofFn_append {n : ℕ} (a : Fin n → Bool) (l : List Bool) :
    (List.ofFn a ++ l).drop n = l := by
  have h := drop_app (List.ofFn a) l
  rw [List.length_ofFn] at h
  exact h

lemma card_split (n m : ℕ) (R : List Bool → List Bool → Prop) :
    Nat.card {z : Fin (n + m) → Bool // R ((List.ofFn z).take n) ((List.ofFn z).drop n)} =
      ∑ r : Fin m → Bool, Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} := by
  classical
  have e1 : {p : (Fin n → Bool) × (Fin m → Bool) // R (List.ofFn p.1) (List.ofFn p.2)} ≃
      {z : Fin (n + m) → Bool // R ((List.ofFn z).take n) ((List.ofFn z).drop n)} :=
    (appEquiv n m).subtypeEquiv (fun p => by
      show _ ↔ R ((List.ofFn (Fin.append p.1 p.2)).take n)
        ((List.ofFn (Fin.append p.1 p.2)).drop n)
      rw [List.ofFn_fin_append, take_ofFn_append, drop_ofFn_append])
  have e2 : {p : (Fin n → Bool) × (Fin m → Bool) // R (List.ofFn p.1) (List.ofFn p.2)} ≃
      Σ r : Fin m → Bool, {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} :=
    { toFun := fun p => ⟨p.1.2, p.1.1, p.2⟩
      invFun := fun s => ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e1, Nat.card_congr e2]
  first
  | exact Nat.card_sigma
  | (rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
     refine Finset.sum_congr rfl (fun r _ => ?_)
     rw [Nat.card_eq_fintype_card])
  | simp [Nat.card_eq_fintype_card, Fintype.card_sigma]

lemma split_lt (n m : ℕ) (R : List Bool → List Bool → Prop) (t : ℝ)
    (h : ∀ r : Fin m → Bool, prob n (fun x => R x (List.ofFn r)) < t) :
    prob (n + m) (fun z => R (z.take n) (z.drop n)) < t := by
  classical
  simp only [prob] at h ⊢
  rw [card_split n m R]
  have h2 : ∀ r : Fin m → Bool,
      (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ) < t * 2 ^ n := by
    intro r
    have := h r
    rwa [div_lt_iff₀ (by positivity)] at this
  have hsum : (∑ r : Fin m → Bool,
      (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ)) <
      ∑ _r : Fin m → Bool, t * (2:ℝ) ^ n :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r _ => h2 r)
  have hconst : (∑ _r : Fin m → Bool, t * (2:ℝ) ^ n) = 2 ^ m * (t * 2 ^ n) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  rw [pow_add]
  nlinarith [hsum, hconst]

theorem main : Hypothesis → Result := by
  rintro ⟨_, hno⟩ F hF
  by_contra hcon
  apply hno
  refine ⟨fun x => F [x], ⟨F, hF, fun x => rfl⟩, ?_⟩
  intro A q hA c
  have h1 : ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ r : List Bool, r.length = q.eval n ∧
        1 / (n : ℝ) ^ c ≤ prob n (fun x => F [A [unary n, F [x], r]] = F [x]) :=
    fun h => hcon ⟨A, q, hA, c, h⟩
  push_neg at h1
  obtain ⟨N, hN⟩ := h1
  refine ⟨N, fun n hn h1n => ?_⟩
  exact split_lt n (q.eval n) (fun x r => F [A [unary n, F [x], r]] = F [x]) _
    (fun r => hN n hn h1n (List.ofFn r) (by simp))
