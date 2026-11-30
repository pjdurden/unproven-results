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
/-- `F` (on one-component inputs) is inverted, for infinitely many lengths `n`, by a fixed
deterministic polynomial-time algorithm using one advice string of length `q n`, on at least
a `1/n^c` fraction of inputs of length `n`. -/
def AdviceInvertible (F : List (List Bool) → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : List Bool, r.length = q.eval n ∧
      1 / (n : ℝ) ^ c ≤ prob n (fun x => F [A [unary n, F [x], r]] = F [x])

/-- Every polynomial-time function is invertible infinitely often by a deterministic
polynomial-time algorithm with polynomial-length advice. -/
def Result : Prop :=
  ∀ F : List (List Bool) → List Bool, PolyTime F → AdviceInvertible F

-- @@ Proof
lemma inv_of_polyTime (hno : ¬ ∃ f : List Bool → List Bool, IsOneWay f)
    (F : List (List Bool) → List Bool) (hF : PolyTime F) :
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
          F [A [unary n, F [z.take n], z.drop n]] = F [z.take n]) := by
  have h1 : ¬ IsOneWay (fun x => F [x]) := fun h => hno ⟨_, h⟩
  have h2 : ¬ ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
      ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
        prob (n + q.eval n) (fun z =>
          F [A [unary n, F [z.take n], z.drop n]] = F [z.take n]) < 1 / (n : ℝ) ^ c := by
    intro h
    unfold IsOneWay at h1
    exact h1 ⟨⟨F, hF, fun x => rfl⟩, h⟩
  push_neg at h2
  obtain ⟨A, q, hA, c, hc⟩ := h2
  exact ⟨A, q, c, hA, hc⟩

def splitEquiv (n k : ℕ) : (Fin (n + k) → Bool) ≃ (Fin k → Bool) × (Fin n → Bool) :=
  ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin k) Bool)).trans
    (Equiv.prodComm (Fin n → Bool) (Fin k → Bool))

lemma splitEquiv_apply (n k : ℕ) (z : Fin (n + k) → Bool) :
    splitEquiv n k z = (fun j => z (Fin.natAdd n j), fun i => z (Fin.castAdd k i)) := by
  first
  | rfl
  | (simp only [splitEquiv, Equiv.trans_apply]; rfl)
  | (ext x <;> simp [splitEquiv])

lemma take_ofFn_add (n k : ℕ) (z : Fin (n + k) → Bool) :
    (List.ofFn z).take n = List.ofFn (fun i => z (Fin.castAdd k i)) := by
  rw [List.ofFn_add]
  first
  | exact List.take_left' (by simp)
  | simp [List.take_append_eq_append_take]
  | simp

lemma drop_ofFn_add (n k : ℕ) (z : Fin (n + k) → Bool) :
    (List.ofFn z).drop n = List.ofFn (fun j => z (Fin.natAdd n j)) := by
  rw [List.ofFn_add]
  first
  | exact List.drop_left' (by simp)
  | simp [List.drop_append_eq_append_drop]
  | simp

lemma card_split (P : List Bool → List Bool → Prop) (n k : ℕ) :
    Nat.card {z : Fin (n + k) → Bool // P ((List.ofFn z).take n) ((List.ofFn z).drop n)} =
      ∑ b : Fin k → Bool, Nat.card {a : Fin n → Bool // P (List.ofFn a) (List.ofFn b)} := by
  classical
  have h1 : Nat.card {z : Fin (n + k) → Bool // P ((List.ofFn z).take n) ((List.ofFn z).drop n)} =
      Nat.card {p : (Fin k → Bool) × (Fin n → Bool) // P (List.ofFn p.2) (List.ofFn p.1)} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (splitEquiv n k) ?_
    intro z
    simp only [splitEquiv_apply, take_ofFn_add, drop_ofFn_add]
  rw [h1]
  have h2 := Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun (b : Fin k → Bool) (a : Fin n → Bool) => P (List.ofFn a) (List.ofFn b)))
  refine h2.trans ?_
  first
  | exact Nat.card_sigma
  | (rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; simp only [Nat.card_eq_fintype_card])

lemma exists_good_coins (P : List Bool → List Bool → Prop) (n k : ℕ) (ε : ℝ)
    (h : ε ≤ prob (n + k) (fun z => P (z.take n) (z.drop n))) :
    ∃ r : List Bool, r.length = k ∧ ε ≤ prob n (fun x => P x r) := by
  by_contra hcon
  push_neg at hcon
  have hslice : ∀ b : Fin k → Bool,
      (Nat.card {a : Fin n → Bool // P (List.ofFn a) (List.ofFn b)} : ℝ) < ε * 2 ^ n := by
    intro b
    have := hcon (List.ofFn b) (by simp)
    unfold prob at this
    rwa [div_lt_iff₀ (by positivity)] at this
  have h' : ε * 2 ^ (n + k) ≤
      (Nat.card {z : Fin (n + k) → Bool // P ((List.ofFn z).take n) ((List.ofFn z).drop n)} : ℝ) := by
    have := h
    unfold prob at this
    rwa [le_div_iff₀ (by positivity)] at this
  rw [card_split P n k, Nat.cast_sum] at h'
  have hsum : ∑ b : Fin k → Bool,
      (Nat.card {a : Fin n → Bool // P (List.ofFn a) (List.ofFn b)} : ℝ) <
      ∑ b : Fin k → Bool, ε * (2 : ℝ) ^ n :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ => hslice b)
  have hconst : ∑ b : Fin k → Bool, ε * (2 : ℝ) ^ n = (2 : ℝ) ^ k * (ε * 2 ^ n) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    simp
  have hpow : ε * (2 : ℝ) ^ (n + k) = (2 : ℝ) ^ k * (ε * 2 ^ n) := by
    rw [pow_add]; ring
  linarith

theorem main : Hypothesis → Result := by
  intro hH
  obtain ⟨-, hno⟩ := hH
  unfold Result AdviceInvertible
  intro F hF
  obtain ⟨A, q, c, hA, hc⟩ := inv_of_polyTime hno F hF
  refine ⟨A, q, c, hA, fun N => ?_⟩
  obtain ⟨n, hNn, hn1, hp⟩ := hc N
  obtain ⟨r, hr, hp'⟩ :=
    exists_good_coins (fun x r => F [A [unary n, F [x], r]] = F [x]) n (q.eval n) _ hp
  exact ⟨n, hNn, hn1, r, hr, hp'⟩
