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
/-- `A` (with coin length `q`) decides `L` with error probability strictly below `1/4`
on every instance in the support of the sampled distribution `S (1^n; s)`, for all `n`
and every value of the auxiliary parameter `k ≥ 1`. A "don't know" output counts as
an error. -/
def DecidesOnSupport (L : Set (List Bool)) (S : List (List Bool) → List Bool)
    (m : Polynomial ℕ) (A : List (List Bool) → List Bool) (q : Polynomial ℕ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → ∀ s : List Bool, s.length = m.eval n →
    prob (q.eval (n + k)) (fun r =>
      A [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s])) < 1 / 4

/-- Some NP language with a polynomial-time sampler cannot be decided with bounded error
by any polynomial-time randomized algorithm, even restricted to sampled instances. -/
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧
      ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
        ¬ DecidesOnSupport L S m A q

-- @@ Proof
lemma prob_mono {m : ℕ} {P Q : List Bool → Prop} (h : ∀ x, P x → Q x) :
    prob m P ≤ prob m Q := by
  unfold prob
  have hc : Nat.card {r : Fin m → Bool // P (List.ofFn r)} ≤
      Nat.card {r : Fin m → Bool // Q (List.ofFn r)} := by
    apply Nat.card_le_card_of_injective
      (fun r : {r : Fin m → Bool // P (List.ofFn r)} =>
        (⟨r.1, h _ r.2⟩ : {r : Fin m → Bool // Q (List.ofFn r)}))
    intro a b hab
    apply Subtype.ext
    simpa using congrArg Subtype.val hab
  have hc' : (Nat.card {r : Fin m → Bool // P (List.ofFn r)} : ℝ) ≤
      (Nat.card {r : Fin m → Bool // Q (List.ofFn r)} : ℝ) := by
    exact_mod_cast hc
  gcongr

lemma prob_eq_zero {m : ℕ} {P : List Bool → Prop}
    (h : ∀ r : Fin m → Bool, ¬ P (List.ofFn r)) : prob m P = 0 := by
  unfold prob
  have : IsEmpty {r : Fin m → Bool // P (List.ofFn r)} := ⟨fun r => h r.1 r.2⟩
  rw [Nat.card_of_isEmpty]
  simp

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis NPHardOnAverage at h
  obtain ⟨⟨L, S, m, hNP, hS, hhard⟩, -⟩ := h
  unfold Result
  refine ⟨L, S, m, hNP, hS, ?_⟩
  intro A q hA hdec
  unfold DecidesOnSupport at hdec
  apply hhard
  unfold InAvgBPP
  refine ⟨A, q, hA, ?_⟩
  intro n k hk
  refine ⟨?_, ?_⟩
  · intro s hs
    have h1 := hdec n k hk s hs
    have h2 : prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s]) ∧
          A [S [unary n, s], unary n, unary k, r] ≠ []) ≤
        prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s])) :=
      prob_mono (fun r hr => hr.1)
    linarith
  · have hzero : prob (m.eval n) (fun s => (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] = [])) = 0 := by
      apply prob_eq_zero
      intro r hle
      have hle' : (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r' =>
          A [S [unary n, List.ofFn r], unary n, unary k, r'] = []) := hle
      have hlen : (List.ofFn r).length = m.eval n := by simp
      have hlt := hdec n k hk (List.ofFn r) hlen
      have hmono : prob (q.eval (n + k)) (fun r' =>
            A [S [unary n, List.ofFn r], unary n, unary k, r'] = []) ≤
          prob (q.eval (n + k)) (fun r' =>
            A [S [unary n, List.ofFn r], unary n, unary k, r'] ≠
              answer L (S [unary n, List.ofFn r])) := by
        apply prob_mono
        intro r' h' h''
        rw [h'] at h''
        simp [answer] at h''
      linarith
    rw [hzero]
    positivity
