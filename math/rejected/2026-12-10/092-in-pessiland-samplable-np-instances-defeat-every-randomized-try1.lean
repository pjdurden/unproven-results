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
def Result : Prop :=
  (∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧
    ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
      ∃ n k : ℕ, 1 ≤ k ∧ ∃ s : List Bool, s.length = m.eval n ∧
        (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s]))) ∧
  ∀ (F : List (List Bool) → List Bool), PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
      ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
          F [A [unary n, F [z.take n], z.drop n]] = F [z.take n])

-- @@ Proof
lemma prob_mono {m : ℕ} {P Q : List Bool → Prop} (h : ∀ l, P l → Q l) :
    prob m P ≤ prob m Q := by
  unfold prob
  have hinj : Function.Injective
      (fun x : {r : Fin m → Bool // P (List.ofFn r)} =>
        (⟨x.1, h _ x.2⟩ : {r : Fin m → Bool // Q (List.ofFn r)})) := by
    intro a b hab
    apply Subtype.ext
    have h' := congrArg (fun y : {r : Fin m → Bool // Q (List.ofFn r)} => y.1) hab
    simpa using h'
  have hc : Nat.card {r : Fin m → Bool // P (List.ofFn r)} ≤
      Nat.card {r : Fin m → Bool // Q (List.ofFn r)} :=
    Nat.card_le_card_of_injective _ hinj
  have hc' : (Nat.card {r : Fin m → Bool // P (List.ofFn r)} : ℝ) ≤
      (Nat.card {r : Fin m → Bool // Q (List.ofFn r)} : ℝ) := by
    exact_mod_cast hc
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hc' (by positivity)

lemma prob_eq_zero {m : ℕ} {P : List Bool → Prop}
    (h : ∀ r : Fin m → Bool, ¬ P (List.ofFn r)) : prob m P = 0 := by
  unfold prob
  have : IsEmpty {r : Fin m → Bool // P (List.ofFn r)} := ⟨fun x => h x.1 x.2⟩
  rw [Nat.card_of_isEmpty]
  simp

lemma nil_ne_answer {L : Set (List Bool)} {x y : List Bool} (h : y = []) :
    y ≠ answer L x := by
  rw [h]
  simp [answer]

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis NPHardOnAverage at h
  obtain ⟨⟨L, S, m, hL, hS, hhard⟩, hno⟩ := h
  refine ⟨⟨L, S, m, hL, hS, fun A q hA => ?_⟩, ?_⟩
  · by_contra hcon
    push_neg at hcon
    apply hhard
    unfold InAvgBPP
    refine ⟨A, q, hA, fun n k hk => ⟨fun s hs => ?_, ?_⟩⟩
    · refine le_trans (prob_mono ?_) (hcon n k hk s hs).le
      intro r hr
      exact And.left hr
    · refine le_trans (le_of_eq (prob_eq_zero ?_)) (by positivity)
      intro r hr
      have h1 := hcon n k hk (List.ofFn r) (by simp)
      have h2 := prob_mono (m := q.eval (n + k))
        (P := fun r' => A [S [unary n, List.ofFn r], unary n, unary k, r'] = [])
        (Q := fun r' => A [S [unary n, List.ofFn r], unary n, unary k, r'] ≠
          answer L (S [unary n, List.ofFn r]))
        (fun l hl => nil_ne_answer hl)
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans hr h2) h1)
  · intro F hF
    have h2 : ¬ ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
        ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
          prob (n + q.eval n) (fun z =>
            F [A [unary n, F [z.take n], z.drop n]] = F [z.take n]) < 1 / (n : ℝ) ^ c :=
      fun h => hno ⟨fun x => F [x], And.intro ⟨F, hF, fun x => rfl⟩ h⟩
    push_neg at h2
    exact h2
