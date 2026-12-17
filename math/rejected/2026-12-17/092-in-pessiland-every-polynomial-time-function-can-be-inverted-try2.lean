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
/-- Every polynomial-time function `x ↦ F [x]` has a polynomial-time inverter `A` with a
coin length `q` and an exponent `c` such that, for infinitely many lengths `n`, a single
fixed coin string `r` makes `A` invert `F` on at least a `1/n^c` fraction of all inputs of
length `n`. -/
def Result : Prop :=
  ∀ F : List (List Bool) → List Bool, PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : List Bool, r.length = q.eval n ∧
        1 / (n : ℝ) ^ c ≤ prob n (fun x => F [A [unary n, F [x], r]] = F [x])

-- @@ Proof
def splitEquiv (m q : ℕ) : (Fin m → Bool) × (Fin q → Bool) ≃ (Fin (m + q) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd q i), fun i => z (Fin.natAdd m i))
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp [Fin.append_left, Fin.append_right]
  right_inv z := by
    first
      | exact Fin.append_castAdd_natAdd
      | (funext i; induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right])

lemma ofFn_append_take (m q : ℕ) (a : Fin m → Bool) (b : Fin q → Bool) :
    (List.ofFn (Fin.append a b)).take m = List.ofFn a ∧
      (List.ofFn (Fin.append a b)).drop m = List.ofFn b := by
  have h1 : List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
    first
      | exact List.ofFn_fin_append a b
      | (simp [List.ofFn_fin_append]; done)
      | (rw [List.ofFn_add]; simp)
  rw [h1]
  constructor
  · first
      | (simp; done)
      | exact List.take_left' (by simp)
      | (simp [List.take_append_eq_append_take, List.take_of_length_le]; done)
  · first
      | (simp; done)
      | exact List.drop_left' (by simp)
      | (simp [List.drop_append_eq_append_drop, List.drop_eq_nil_of_le]; done)

lemma card_split (m q : ℕ) (P : List Bool → List Bool → Prop) :
    Nat.card {z : Fin (m + q) → Bool // P ((List.ofFn z).take m) ((List.ofFn z).drop m)} =
      ∑ y : Fin q → Bool, Nat.card {x : Fin m → Bool // P (List.ofFn x) (List.ofFn y)} := by
  classical
  have e1 : {p : (Fin m → Bool) × (Fin q → Bool) // P (List.ofFn p.1) (List.ofFn p.2)} ≃
      {z : Fin (m + q) → Bool // P ((List.ofFn z).take m) ((List.ofFn z).drop m)} :=
    (splitEquiv m q).subtypeEquiv (fun p => by
      obtain ⟨h1, h2⟩ := ofFn_append_take m q p.1 p.2
      show _ ↔ P ((List.ofFn (Fin.append p.1 p.2)).take m)
        ((List.ofFn (Fin.append p.1 p.2)).drop m)
      rw [h1, h2])
  have e2 : {p : (Fin m → Bool) × (Fin q → Bool) // P (List.ofFn p.1) (List.ofFn p.2)} ≃
      (Σ y : Fin q → Bool, {x : Fin m → Bool // P (List.ofFn x) (List.ofFn y)}) :=
    { toFun := fun p => ⟨p.1.2, p.1.1, p.2⟩
      invFun := fun s => ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e1.symm.trans e2)]
  first
    | exact Nat.card_sigma
    | (simp [Nat.card_eq_fintype_card, Fintype.card_sigma]; done)

lemma avg (m q : ℕ) (P : List Bool → List Bool → Prop) (a : ℝ)
    (h : a ≤ prob (m + q) (fun z => P (z.take m) (z.drop m))) :
    ∃ r : List Bool, r.length = q ∧ a ≤ prob m (fun x => P x r) := by
  by_contra hne
  push_neg at hne
  have hy : ∀ y : Fin q → Bool,
      (Nat.card {x : Fin m → Bool // P (List.ofFn x) (List.ofFn y)} : ℝ) < a * 2 ^ m := by
    intro y
    have h1 : (Nat.card {x : Fin m → Bool // P (List.ofFn x) (List.ofFn y)} : ℝ) / 2 ^ m < a :=
      hne (List.ofFn y) (by simp)
    rwa [div_lt_iff₀ (by positivity)] at h1
  have hsum : ((∑ y : Fin q → Bool,
      Nat.card {x : Fin m → Bool // P (List.ofFn x) (List.ofFn y)} : ℕ) : ℝ)
        < ∑ _y : Fin q → Bool, a * 2 ^ m := by
    push_cast
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun y _ => hy y)
  have hc : (Fintype.card (Fin q → Bool) : ℝ) = 2 ^ q := by
    first
      | (simp; done)
      | (simp [Fintype.card_fun]; done)
      | (simp [Fintype.card_pi]; done)
  have hcard : (∑ _y : Fin q → Bool, a * (2 : ℝ) ^ m) = a * 2 ^ m * 2 ^ q := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    ring
  have h' : a ≤ (Nat.card {z : Fin (m + q) → Bool //
      P ((List.ofFn z).take m) ((List.ofFn z).drop m)} : ℝ) / 2 ^ (m + q) := h
  rw [card_split m q P, le_div_iff₀ (by positivity)] at h'
  rw [hcard] at hsum
  have hp : a * (2 : ℝ) ^ (m + q) = a * 2 ^ m * 2 ^ q := by
    rw [pow_add]; ring
  linarith

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  obtain ⟨-, hno⟩ := h
  unfold Result
  intro F hF
  by_contra hcon
  apply hno
  refine ⟨fun x => F [x], ?_⟩
  unfold IsOneWay
  refine ⟨⟨F, hF, fun x => rfl⟩, ?_⟩
  intro A q hA c
  by_contra hN
  push_neg at hN
  apply hcon
  refine ⟨A, q, c, hA, fun N => ?_⟩
  obtain ⟨n, hNn, hn1, hp⟩ := hN N
  obtain ⟨r, hr, hpr⟩ :=
    avg n (q.eval n) (fun x r => F [A [unary n, F [x], r]] = F [x]) _ hp
  exact ⟨n, hNn, hn1, r, hr, hpr⟩
