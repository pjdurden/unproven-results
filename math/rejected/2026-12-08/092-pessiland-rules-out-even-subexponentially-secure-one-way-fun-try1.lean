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
/-- Every polynomial-time computable function has one polynomial-time inverter that,
for every `ε > 0`, succeeds with probability at least `2^(-n^ε)` on infinitely many
input lengths `n`: no function is even subexponentially one-way. -/
def Result : Prop :=
  ∀ f : List Bool → List Bool,
    (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        (2 : ℝ) ^ (-((n : ℝ) ^ ε)) ≤
          prob (n + q.eval n) (fun z =>
            f (A [unary n, f (z.take n), z.drop n]) = f (z.take n))

-- @@ Proof
lemma key (c : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → (2 : ℝ) ^ (-((n : ℝ) ^ ε)) ≤ 1 / (n : ℝ) ^ c := by
  have h1 : Filter.Tendsto
      (fun x : ℝ => (x ^ ε) ^ ((c : ℝ) / ε) * Real.exp (-(Real.log 2) * x ^ ε))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((c : ℝ) / ε) (Real.log 2)
      (Real.log_pos one_lt_two)).comp (tendsto_rpow_atTop hε)
  have h2 := h1.eventually (gt_mem_nhds one_pos)
  have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h2
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h3
  refine ⟨max M 1, fun n hn => ?_⟩
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hx : (0 : ℝ) < n := by exact_mod_cast hn1
  have hg : ((n : ℝ) ^ ε) ^ ((c : ℝ) / ε) * Real.exp (-(Real.log 2) * (n : ℝ) ^ ε) < 1 :=
    hM n hnM
  have hce : ε * ((c : ℝ) / ε) = (c : ℝ) := by field_simp
  have e1 : ((n : ℝ) ^ ε) ^ ((c : ℝ) / ε) = (n : ℝ) ^ c := by
    rw [← Real.rpow_mul hx.le, hce, Real.rpow_natCast]
  have e2 : Real.exp (-(Real.log 2) * (n : ℝ) ^ ε) = (2 : ℝ) ^ (-((n : ℝ) ^ ε)) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    ring
  rw [e1, e2] at hg
  rw [le_div_iff₀ (pow_pos hx c)]
  linarith [mul_comm ((2 : ℝ) ^ (-((n : ℝ) ^ ε))) ((n : ℝ) ^ c)]

theorem main : Hypothesis → Result := by
  intro h f hF
  have hno : ¬ IsOneWay f := fun hf => h.2 ⟨f, hf⟩
  unfold IsOneWay at hno
  push_neg at hno
  obtain ⟨A, q, hA, c, hc⟩ := hno hF
  refine ⟨A, q, hA, fun ε hε N => ?_⟩
  obtain ⟨M, hM⟩ := key c ε hε
  obtain ⟨n, hn, hn1, hp⟩ := hc (max N M)
  exact ⟨n, le_trans (le_max_left _ _) hn, hn1,
    le_trans (hM n (le_trans (le_max_right _ _) hn)) hp⟩
