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
/-- Some NP language has a polynomial-time sampler such that every randomized polynomial-time
algorithm, on some sampled instance, outputs the correct membership bit with probability at
most `3/4`. -/
def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧
    ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
      ∃ n k : ℕ, 1 ≤ k ∧ ∃ s : List Bool, s.length = m.eval n ∧
        prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] = answer L (S [unary n, s])) ≤ 3 / 4

-- @@ Proof
lemma card_total (m : ℕ) : Nat.card (Fin m → Bool) = 2 ^ m := by
  rw [Nat.card_eq_fintype_card]
  simp

lemma prob_add_compl (m : ℕ) (P : List Bool → Prop) :
    prob m P + prob m (fun x => ¬ P x) = 1 := by
  classical
  have e : {r : Fin m → Bool // P (List.ofFn r)} ⊕ {r : Fin m → Bool // ¬ P (List.ofFn r)}
      ≃ (Fin m → Bool) := Equiv.sumCompl _
  have h1 := Nat.card_congr e
  rw [Nat.card_sum, card_total] at h1
  have h2 : (Nat.card {r : Fin m → Bool // P (List.ofFn r)} : ℝ) +
      (Nat.card {r : Fin m → Bool // ¬ P (List.ofFn r)} : ℝ) = 2 ^ m := by
    exact_mod_cast h1
  unfold prob
  rw [← add_div, h2, div_self (by positivity)]

lemma prob_mono (m : ℕ) {P Q : List Bool → Prop} (h : ∀ x, P x → Q x) :
    prob m P ≤ prob m Q := by
  have hinj : Function.Injective
      (fun x : {r : Fin m → Bool // P (List.ofFn r)} =>
        (⟨x.1, h _ x.2⟩ : {r : Fin m → Bool // Q (List.ofFn r)})) := by
    intro a b hab
    apply Subtype.ext
    have hv := congrArg Subtype.val hab
    exact hv
  have hc : Nat.card {r : Fin m → Bool // P (List.ofFn r)} ≤
      Nat.card {r : Fin m → Bool // Q (List.ofFn r)} :=
    Nat.card_le_card_of_injective _ hinj
  have hc' : (Nat.card {r : Fin m → Bool // P (List.ofFn r)} : ℝ) ≤
      Nat.card {r : Fin m → Bool // Q (List.ofFn r)} := by
    exact_mod_cast hc
  unfold prob
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hc' (by positivity)

lemma prob_eq_zero_of (N : ℕ) (P : List Bool → Prop)
    (h : ∀ s : List Bool, s.length = N → ¬ P s) : prob N P = 0 := by
  have hE : IsEmpty {r : Fin N → Bool // P (List.ofFn r)} :=
    ⟨fun x => h _ (by simp) x.2⟩
  unfold prob
  rw [@Nat.card_of_isEmpty _ hE]
  simp

lemma answer_ne_nil (L : Set (List Bool)) (x : List Bool) : answer L x ≠ [] := by
  unfold answer
  exact List.cons_ne_nil _ _

lemma key (N : ℕ) (out : List Bool → List Bool) (a : List Bool) (ha : a ≠ [])
    (h : (3 / 4 : ℝ) < prob N (fun r => out r = a)) :
    prob N (fun r => out r ≠ a ∧ out r ≠ []) ≤ 1 / 4 ∧
      prob N (fun r => out r = []) < 1 / 4 := by
  have hsum : prob N (fun r => out r = a) + prob N (fun r => ¬ (out r = a)) = 1 :=
    prob_add_compl N (fun r => out r = a)
  have h1 : prob N (fun r => out r ≠ a ∧ out r ≠ []) ≤ prob N (fun r => ¬ (out r = a)) :=
    prob_mono N (fun x (hx : out x ≠ a ∧ out x ≠ []) => hx.1)
  have h2 : prob N (fun r => out r = []) ≤ prob N (fun r => ¬ (out r = a)) :=
    prob_mono N (fun x (hx : out x = []) (hxa : out x = a) => ha (hxa.symm.trans hx))
  constructor <;> linarith

theorem main : Hypothesis → Result := by
  rintro ⟨⟨L, S, m, hL, hS, hhard⟩, -⟩
  unfold Result
  refine ⟨L, S, m, hL, hS, ?_⟩
  intro A q hA
  by_contra hcon
  push_neg at hcon
  apply hhard
  unfold InAvgBPP
  refine ⟨A, q, hA, fun n k hk => ⟨fun s hs => ?_, ?_⟩⟩
  · exact (key _ _ _ (answer_ne_nil L _) (hcon n k hk s hs)).1
  · have hz := prob_eq_zero_of (m.eval n)
      (fun s => (1 / 4 : ℝ) ≤ prob (q.eval (n + k))
        (fun r => A [S [unary n, s], unary n, unary k, r] = []))
      (fun s hs hP => absurd hP
        (not_le.mpr (key _ _ _ (answer_ne_nil L _) (hcon n k hk s hs)).2))
    exact hz.trans_le (by positivity)
