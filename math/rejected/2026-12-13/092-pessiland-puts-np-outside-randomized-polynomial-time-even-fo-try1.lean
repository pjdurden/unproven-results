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
/-- `A`, using `q.eval (n + k)` random coins, decides `L` in the worst case while being
allowed to abstain (output the empty string): on every input it is wrong without
abstaining with probability at most `1/4`, and abstains with probability below `1/4`. -/
def DecidesWithAbstention (L : Set (List Bool)) (A : List (List Bool) → List Bool)
    (q : Polynomial ℕ) : Prop :=
  ∀ x : List Bool, ∀ n k : ℕ, 1 ≤ k →
    prob (q.eval (n + k)) (fun r =>
      A [x, unary n, unary k, r] ≠ answer L x ∧
      A [x, unary n, unary k, r] ≠ []) ≤ 1 / 4 ∧
    prob (q.eval (n + k)) (fun r => A [x, unary n, unary k, r] = []) < 1 / 4

/-- Some NP language has no randomized polynomial-time decider, even one allowed to
abstain. -/
def Result : Prop :=
  ∃ L : Set (List Bool), InNP L ∧
    ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ),
      PolyTime A → ¬ DecidesWithAbstention L A q

-- @@ Proof
lemma prob_eq_zero {m : ℕ} {P : List Bool → Prop} (h : ∀ x, ¬ P x) : prob m P = 0 := by
  unfold prob
  haveI : IsEmpty {r : Fin m → Bool // P (List.ofFn r)} := ⟨fun r => h _ r.2⟩
  simp [Nat.card_of_isEmpty]

theorem main : Hypothesis → Result := by
  rintro ⟨⟨L, S, m, hL, _hS, hhard⟩, -⟩
  refine ⟨L, hL, ?_⟩
  intro A q hA hdec
  apply hhard
  refine ⟨A, q, hA, ?_⟩
  intro n k hk
  refine ⟨fun s _ => (hdec (S [unary n, s]) n k hk).1, ?_⟩
  rw [prob_eq_zero]
  · positivity
  · intro s hs
    exact (not_le.mpr (hdec (S [unary n, s]) n k hk).2) hs
