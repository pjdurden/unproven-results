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
/-- Every polynomial-time computable function admits a polynomial-time algorithm that,
for infinitely many lengths `n`, with a single fixed advice string `r` of polynomial
length, inverts it on at least a `1/n^c` fraction of the inputs of length `n`. -/
def Result : Prop :=
  ∀ f : List Bool → List Bool,
    (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : List Bool, r.length = q.eval n ∧
        (2 : ℝ) ^ n / (n : ℝ) ^ c ≤
          (Nat.card {x : Fin n → Bool //
            f (A [unary n, f (List.ofFn x), r]) = f (List.ofFn x)} : ℝ)

-- @@ Proof
lemma natcard_sigma {α : Type*} [Fintype α] (β : α → Type*) [∀ a, Finite (β a)] :
    Nat.card (Σ a, β a) = ∑ a, Nat.card (β a) := by
  classical
  haveI : ∀ a, Fintype (β a) := fun a => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Nat.card_eq_fintype_card]

lemma avg (n Q : ℕ) (P : List Bool → List Bool → Prop) (t : ℝ)
    (h : t ≤ (Nat.card {z : Fin (n + Q) → Bool //
        P ((List.ofFn z).take n) ((List.ofFn z).drop n)} : ℝ) / 2 ^ (n + Q)) :
    ∃ r : Fin Q → Bool, t * 2 ^ n ≤
      (Nat.card {x : Fin n → Bool // P (List.ofFn x) (List.ofFn r)} : ℝ) := by
  classical
  by_contra hc
  push_neg at hc
  let e : (Fin (n + Q) → Bool) ≃ (Fin Q → Bool) × (Fin n → Bool) :=
    ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodComm _ _)
  have hsplit : ∀ z : Fin (n + Q) → Bool,
      List.ofFn z = List.ofFn (e z).2 ++ List.ofFn (e z).1 := by
    intro z
    rw [List.ofFn_add]
    rfl
  have hlen1 : ∀ z : Fin (n + Q) → Bool, (List.ofFn z).take n = List.ofFn (e z).2 := by
    intro z
    rw [hsplit z]
    first
      | exact List.take_left' (by simp)
      | simp [List.take_append_eq_append_take]
      | simp
  have hlen2 : ∀ z : Fin (n + Q) → Bool, (List.ofFn z).drop n = List.ofFn (e z).1 := by
    intro z
    rw [hsplit z]
    first
      | exact List.drop_left' (by simp)
      | simp [List.drop_append_eq_append_drop]
      | simp
  have E : {z : Fin (n + Q) → Bool // P ((List.ofFn z).take n) ((List.ofFn z).drop n)} ≃
      Σ r : Fin Q → Bool, {x : Fin n → Bool // P (List.ofFn x) (List.ofFn r)} :=
    (e.subtypeEquiv (q := fun c : (Fin Q → Bool) × (Fin n → Bool) =>
        P (List.ofFn c.2) (List.ofFn c.1))
      (fun z => by rw [hlen1 z, hlen2 z])).trans
      (Equiv.subtypeProdEquivSigmaSubtype (fun r x => P (List.ofFn x) (List.ofFn r)))
  have hcard := Nat.card_congr E
  rw [natcard_sigma] at hcard
  have hsum : (Nat.card {z : Fin (n + Q) → Bool //
      P ((List.ofFn z).take n) ((List.ofFn z).drop n)} : ℝ) < t * 2 ^ n * 2 ^ Q := by
    rw [hcard, Nat.cast_sum]
    refine lt_of_lt_of_eq
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r _ => hc r)) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  have h' := (le_div_iff₀ (by positivity)).mp h
  have e2 : t * (2 : ℝ) ^ (n + Q) = t * 2 ^ n * 2 ^ Q := by ring
  linarith

theorem main : Hypothesis → Result := by
  intro h f hf
  have hno : ¬ IsOneWay f := fun hw => h.2 ⟨f, hw⟩
  unfold IsOneWay at hno
  push_neg at hno
  obtain ⟨A, q, hA, c, hc⟩ := hno hf
  refine ⟨A, q, c, hA, fun N => ?_⟩
  obtain ⟨n, hNn, hn1, hp⟩ := hc N
  obtain ⟨r, hr⟩ := avg n (q.eval n) (fun x r => f (A [unary n, f x, r]) = f x) _ hp
  refine ⟨n, hNn, hn1, List.ofFn r, by simp, ?_⟩
  have hrw : (2 : ℝ) ^ n / (n : ℝ) ^ c = 1 / (n : ℝ) ^ c * 2 ^ n := by ring
  rw [hrw]
  exact hr
