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
/-- `A` (with coin-length polynomial `q`) inverts `x ↦ F [x]` using a single fixed coin
string per length: for some `c` and infinitely many `n`, some coin string `r` of length
`q n` makes `y ↦ A [1^n, y, r]` find a preimage for at least a `1/n^c` fraction of the
`n`-bit inputs. -/
def FixedCoinInverts (F A : List (List Bool) → List Bool) (q : Polynomial ℕ) : Prop :=
  ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : Fin (q.eval n) → Bool,
    1 / (n : ℝ) ^ c ≤ prob n (fun x => F [A [unary n, F [x], List.ofFn r]] = F [x])

def Result : Prop :=
  (∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧ ¬ InAvgBPP L S m) ∧
  ∀ F : List (List Bool) → List Bool, PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ),
      PolyTime A ∧ FixedCoinInverts F A q

-- @@ Proof
def splitEquiv (n k : ℕ) : (Fin (n + k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) where
  toFun z := (fun i => z (Fin.castAdd k i), fun j => z (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    exact Fin.append_castAdd_natAdd
  right_inv p := by
    exact Prod.ext (funext fun i => Fin.append_left p.1 p.2 i)
      (funext fun j => Fin.append_right p.1 p.2 j)

lemma take_append_len (l₁ l₂ : List Bool) (n : ℕ) (h : l₁.length = n) :
    (l₁ ++ l₂).take n = l₁ := by
  subst h
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih]

lemma drop_append_len (l₁ l₂ : List Bool) (n : ℕ) (h : l₁.length = n) :
    (l₁ ++ l₂).drop n = l₂ := by
  subst h
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih]

lemma ofFn_split (n k : ℕ) (z : Fin (n + k) → Bool) :
    List.ofFn z = List.ofFn (fun i => z (Fin.castAdd k i)) ++
      List.ofFn (fun j => z (Fin.natAdd n j)) := by
  exact List.ofFn_add

lemma split_iff (n k : ℕ) (P : List Bool → List Bool → Prop) (z : Fin (n + k) → Bool) :
    P ((List.ofFn z).take n) ((List.ofFn z).drop n) ↔
      P (List.ofFn (fun i => z (Fin.castAdd k i)))
        (List.ofFn (fun j => z (Fin.natAdd n j))) := by
  have hl : (List.ofFn (fun i => z (Fin.castAdd k i))).length = n := List.length_ofFn
  rw [ofFn_split n k z,
    take_append_len (List.ofFn (fun i => z (Fin.castAdd k i)))
      (List.ofFn (fun j => z (Fin.natAdd n j))) n hl,
    drop_append_len (List.ofFn (fun i => z (Fin.castAdd k i)))
      (List.ofFn (fun j => z (Fin.natAdd n j))) n hl]

def splitSub (n k : ℕ) (P : List Bool → List Bool → Prop) :
    {z : Fin (n + k) → Bool // P ((List.ofFn z).take n) ((List.ofFn z).drop n)} ≃
      {p : (Fin n → Bool) × (Fin k → Bool) // P (List.ofFn p.1) (List.ofFn p.2)} :=
  (splitEquiv n k).subtypeEquiv (fun z => split_iff n k P z)

def prodSigma (n k : ℕ) (P : List Bool → List Bool → Prop) :
    {p : (Fin n → Bool) × (Fin k → Bool) // P (List.ofFn p.1) (List.ofFn p.2)} ≃
      Σ r : Fin k → Bool, {x : Fin n → Bool // P (List.ofFn x) (List.ofFn r)} where
  toFun p := ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
  invFun s := ⟨(s.2.1, s.1), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_split (n k : ℕ) (P : List Bool → List Bool → Prop) :
    Nat.card {z : Fin (n + k) → Bool // P ((List.ofFn z).take n) ((List.ofFn z).drop n)} =
      ∑ r : Fin k → Bool, Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn r)} := by
  rw [Nat.card_congr ((splitSub n k P).trans (prodSigma n k P))]
  exact Nat.card_sigma

lemma averaging (n k : ℕ) (P : List Bool → List Bool → Prop) (ε : ℝ)
    (h : ε ≤ prob (n + k) (fun z => P (z.take n) (z.drop n))) :
    ∃ r : Fin k → Bool, ε ≤ prob n (fun x => P x (List.ofFn r)) := by
  by_contra hne
  push_neg at hne
  have hc0 := card_split n k P
  have h' : ε ≤ ((∑ r : Fin k → Bool,
      Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn r)} : ℕ) : ℝ) /
        2 ^ (n + k) := by
    rw [← hc0]
    exact h
  rw [Nat.cast_sum, le_div_iff₀ (by positivity)] at h'
  have hlt : ∀ r : Fin k → Bool,
      (Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn r)} : ℝ) < ε * 2 ^ n := by
    intro r
    have h2 : (Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn r)} : ℝ) /
        2 ^ n < ε := hne r
    rwa [div_lt_iff₀ (by positivity)] at h2
  have hsum : ∑ r : Fin k → Bool,
      (Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn r)} : ℝ) <
        ∑ r : Fin k → Bool, ε * 2 ^ n :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r _ => hlt r)
  have hc : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
    simp
  rw [Finset.sum_const, hc, nsmul_eq_mul] at hsum
  have e : ((2 ^ k : ℕ) : ℝ) * (ε * 2 ^ n) = ε * 2 ^ (n + k) := by
    push_cast
    rw [pow_add]
    ring
  rw [e] at hsum
  linarith

theorem main : Hypothesis → Result := by
  rintro ⟨hhard, hno⟩
  refine ⟨hhard, ?_⟩
  intro F hF
  have h1 : ¬ IsOneWay (fun x => F [x]) := fun h => hno ⟨_, h⟩
  unfold IsOneWay at h1
  push_neg at h1
  obtain ⟨A, q, hA, c, hc⟩ := h1 ⟨F, hF, fun x => rfl⟩
  refine ⟨A, q, hA, c, fun N => ?_⟩
  obtain ⟨n, hn1, hn2, hn3⟩ := hc N
  obtain ⟨r, hr⟩ :=
    averaging n (q.eval n) (fun x r => F [A [unary n, F [x], r]] = F [x]) _ hn3
  exact ⟨n, hn1, hn2, r, hr⟩
