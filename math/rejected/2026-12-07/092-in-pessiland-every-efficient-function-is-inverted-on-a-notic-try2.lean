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
/-- `f` is computable in polynomial time as a one-argument function. -/
def EfficientlyComputable (f : List Bool → List Bool) : Prop :=
  ∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x

def Result : Prop :=
  ∀ f : List Bool → List Bool, EfficientlyComputable f →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ ∃ r : Fin (q.eval n) → Bool,
        (2 ^ n : ℝ) ≤ (n : ℝ) ^ c * (Nat.card {x : Fin n → Bool //
          f (A [unary n, f (List.ofFn x), List.ofFn r]) = f (List.ofFn x)} : ℝ)

-- @@ Proof
lemma card_sub {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {a // P a} = (Finset.univ.filter P).card := by
  first
  | (rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
  | (rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype P)
  | (rw [Nat.card_eq_fintype_card]; convert Fintype.card_subtype P)
  | simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma ofFn_split {n m : ℕ} (z : Fin (n + m) → Bool) :
    List.ofFn z = List.ofFn (fun i : Fin n => z (Fin.castAdd m i)) ++
      List.ofFn (fun j : Fin m => z (Fin.natAdd n j)) := by
  first
  | exact List.ofFn_add z
  | exact List.ofFn_add
  | rw [List.ofFn_add]
  | (conv_lhs => rw [← Fin.append_castAdd_natAdd (f := z)]
     exact List.ofFn_fin_append _ _)

lemma take_split {n m : ℕ} (z : Fin (n + m) → Bool) :
    (List.ofFn z).take n = List.ofFn (fun i : Fin n => z (Fin.castAdd m i)) := by
  rw [ofFn_split z]
  first
  | exact List.take_left' (by simp)
  | simp

lemma drop_split {n m : ℕ} (z : Fin (n + m) → Bool) :
    (List.ofFn z).drop n = List.ofFn (fun j : Fin m => z (Fin.natAdd n j)) := by
  rw [ofFn_split z]
  first
  | exact List.drop_left' (by simp)
  | simp

lemma card_split (n m : ℕ) (R : List Bool → List Bool → Prop) :
    Nat.card {z : Fin (n + m) → Bool // R ((List.ofFn z).take n) ((List.ofFn z).drop n)} ≤
      ∑ r : Fin m → Bool, Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} := by
  classical
  have hR : ∀ r : Fin m → Bool, Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} =
      (Finset.univ.filter (fun x : Fin n → Bool => R (List.ofFn x) (List.ofFn r))).card :=
    fun r => card_sub _
  have hL : Nat.card {z : Fin (n + m) → Bool // R ((List.ofFn z).take n) ((List.ofFn z).drop n)} =
      (Finset.univ.filter (fun z : Fin (n + m) → Bool =>
        R ((List.ofFn z).take n) ((List.ofFn z).drop n))).card := card_sub _
  rw [hL]
  simp only [hR]
  have hmaps : ∀ z ∈ Finset.univ.filter (fun z : Fin (n + m) → Bool =>
        R ((List.ofFn z).take n) ((List.ofFn z).drop n)),
      (fun j : Fin m => z (Fin.natAdd n j)) ∈ (Finset.univ : Finset (Fin m → Bool)) :=
    fun _ _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun z : Fin (n + m) → Bool => fun j : Fin m => z (Fin.natAdd n j)) hmaps]
  apply Finset.sum_le_sum
  intro r _
  refine Finset.card_le_card_of_injOn
    (fun z : Fin (n + m) → Bool => fun i : Fin n => z (Fin.castAdd m i)) ?_ ?_
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨hRz, hzr⟩ := hz
    rw [take_split z, drop_split z] at hRz
    subst hzr
    exact hRz
  · intro z1 hz1 z2 hz2 hfe
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    have e1 : (fun i : Fin n => z1 (Fin.castAdd m i)) = (fun i => z2 (Fin.castAdd m i)) := hfe
    have e2 : (fun j : Fin m => z1 (Fin.natAdd n j)) = (fun j => z2 (Fin.natAdd n j)) :=
      hz1.2.trans hz2.2.symm
    apply List.ofFn_injective
    rw [ofFn_split z1, ofFn_split z2, e1, e2]

lemma contra_aux (a b K S : ℝ) (ha : 0 < a) (hb : 0 < b) (hK : 1 / a ≤ K / b)
    (hKS : K ≤ S) (hS : a * S < b) : False := by
  have h1 : 1 / a * (a * b) ≤ K / b * (a * b) :=
    mul_le_mul_of_nonneg_right hK (le_of_lt (mul_pos ha hb))
  have e1 : 1 / a * (a * b) = b := by
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha), one_mul]
  have e2 : K / b * (a * b) = a * K := by
    rw [div_eq_mul_inv]
    calc K * b⁻¹ * (a * b) = a * K * (b⁻¹ * b) := by ring
      _ = a * K := by rw [inv_mul_cancel₀ (ne_of_gt hb), mul_one]
  rw [e1, e2] at h1
  have h2 : a * K ≤ a * S := mul_le_mul_of_nonneg_left hKS (le_of_lt ha)
  linarith

lemma averaging (n m c : ℕ) (hn : 1 ≤ n) (R : List Bool → List Bool → Prop)
    (h : 1 / (n : ℝ) ^ c ≤ prob (n + m) (fun z => R (z.take n) (z.drop n))) :
    ∃ r : Fin m → Bool, (2 ^ n : ℝ) ≤ (n : ℝ) ^ c *
      (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ) := by
  by_contra hcon
  have hlt : ∀ r : Fin m → Bool, (n : ℝ) ^ c *
      (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ) < 2 ^ n :=
    fun r => not_le.mp (fun hle => hcon ⟨r, hle⟩)
  have hsplit := card_split n m R
  have hsplitR : (Nat.card {z : Fin (n + m) → Bool //
      R ((List.ofFn z).take n) ((List.ofFn z).drop n)} : ℝ) ≤
      ∑ r : Fin m → Bool,
        (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ) := by
    exact_mod_cast hsplit
  have hK : 1 / (n : ℝ) ^ c ≤ (Nat.card {z : Fin (n + m) → Bool //
      R ((List.ofFn z).take n) ((List.ofFn z).drop n)} : ℝ) / 2 ^ (n + m) := h
  have hpos : (0 : ℝ) < (n : ℝ) ^ c := pow_pos (Nat.cast_pos.mpr (by omega)) c
  have h2pos : (0 : ℝ) < 2 ^ (n + m) := by positivity
  have hsum : (n : ℝ) ^ c * ∑ r : Fin m → Bool,
      (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ) <
      ∑ _r : Fin m → Bool, (2 : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r _ => hlt r)
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hsumval : ∑ _r : Fin m → Bool, (2 : ℝ) ^ n = 2 ^ (n + m) := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, pow_add]
    push_cast
    ring
  exact contra_aux ((n : ℝ) ^ c) (2 ^ (n + m)) _ _ hpos h2pos hK hsplitR
    (lt_of_lt_of_eq hsum hsumval)

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  obtain ⟨-, hno⟩ := hH
  unfold Result
  intro f hf
  unfold EfficientlyComputable at hf
  obtain ⟨F, hF, hFf⟩ := hf
  have key : ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
      ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
          f (A [unary n, f (z.take n), z.drop n]) = f (z.take n)) := by
    by_contra hcon
    apply hno
    refine ⟨f, ?_⟩
    show IsOneWay f
    unfold IsOneWay
    refine ⟨⟨F, hF, hFf⟩, ?_⟩
    intro A q hA c
    by_contra h2
    apply hcon
    refine ⟨A, q, hA, c, fun N => ?_⟩
    by_contra h3
    apply h2
    refine ⟨N, fun n hn h1 => ?_⟩
    by_contra h4
    exact h3 ⟨n, hn, h1, not_lt.mp h4⟩
  obtain ⟨A, q, hA, c, hc⟩ := key
  refine ⟨A, q, c, hA, fun N => ?_⟩
  obtain ⟨n, hNn, hn1, hprob⟩ := hc N
  exact ⟨n, hNn, hn1,
    averaging n (q.eval n) c hn1 (fun a b => f (A [unary n, f a, b]) = f a) hprob⟩
