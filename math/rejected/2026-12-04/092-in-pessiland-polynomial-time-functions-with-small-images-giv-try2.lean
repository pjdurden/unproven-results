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
/-- Number of distinct values `f` takes on bit strings of length `n`. -/
def imageSize (f : List Bool → List Bool) (n : ℕ) : ℕ :=
  Nat.card (Set.range (fun s : Fin n → Bool => f (List.ofFn s)))

/-- Every polynomial-time `F` admits a probabilistic polynomial-time algorithm that, given
`1^n` and `F x` for uniform `x` of length `n`, outputs a preimage different from `x` with
probability at least `1/n^c - imageSize/2^n`, for infinitely many `n`. -/
def Result : Prop :=
  ∀ F : List (List Bool) → List Bool, PolyTime F →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c - (imageSize (fun x => F [x]) n : ℝ) / 2 ^ n ≤
          prob (n + q.eval n) (fun z =>
            F [A [unary n, F [z.take n], z.drop n]] = F [z.take n] ∧
            A [unary n, F [z.take n], z.drop n] ≠ z.take n)

-- @@ Proof
lemma take_ofFn_add {n q : ℕ} (r : Fin (n + q) → Bool) :
    (List.ofFn r).take n = List.ofFn (fun i : Fin n => r (Fin.castAdd q i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

lemma drop_ofFn_add {n q : ℕ} (r : Fin (n + q) → Bool) :
    (List.ofFn r).drop n = List.ofFn (fun j : Fin q => r (Fin.natAdd n j)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

lemma ofFn_split {n q : ℕ} (r : Fin (n + q) → Bool) :
    List.ofFn r = List.ofFn (fun i : Fin n => r (Fin.castAdd q i)) ++
      List.ofFn (fun j : Fin q => r (Fin.natAdd n j)) := by
  rw [← take_ofFn_add r, ← drop_ofFn_add r, List.take_append_drop]

lemma card_eq_le {n q : ℕ} (f : List Bool → List Bool)
    (g : List Bool → List Bool → List Bool) :
    Nat.card {r : Fin (n + q) → Bool //
        g (f ((List.ofFn r).take n)) ((List.ofFn r).drop n) = (List.ofFn r).take n} ≤
      imageSize f n * 2 ^ q := by
  have key : Function.Injective
      (fun r : {r : Fin (n + q) → Bool //
          g (f ((List.ofFn r).take n)) ((List.ofFn r).drop n) = (List.ofFn r).take n} =>
        ((⟨f (List.ofFn (fun i : Fin n => r.1 (Fin.castAdd q i))), ⟨_, rfl⟩⟩ :
            Set.range (fun s : Fin n → Bool => f (List.ofFn s))),
          fun j : Fin q => r.1 (Fin.natAdd n j))) := by
    rintro ⟨r, hr⟩ ⟨r', hr'⟩ h
    have h1 : f (List.ofFn (fun i : Fin n => r (Fin.castAdd q i))) =
        f (List.ofFn (fun i : Fin n => r' (Fin.castAdd q i))) := by
      have := congrArg (fun p : (Set.range (fun s : Fin n → Bool => f (List.ofFn s))) ×
        (Fin q → Bool) => (p.1 : List Bool)) h
      exact this
    have h2 : (fun j : Fin q => r (Fin.natAdd n j)) =
        (fun j : Fin q => r' (Fin.natAdd n j)) := by
      have := congrArg (fun p : (Set.range (fun s : Fin n → Bool => f (List.ofFn s))) ×
        (Fin q → Bool) => p.2) h
      exact this
    have e1 := hr
    have e2 := hr'
    rw [take_ofFn_add, drop_ofFn_add] at e1 e2
    have hL : List.ofFn (fun i : Fin n => r (Fin.castAdd q i)) =
        List.ofFn (fun i : Fin n => r' (Fin.castAdd q i)) := by
      calc List.ofFn (fun i : Fin n => r (Fin.castAdd q i))
          = g (f (List.ofFn (fun i : Fin n => r (Fin.castAdd q i))))
              (List.ofFn (fun j : Fin q => r (Fin.natAdd n j))) := e1.symm
        _ = g (f (List.ofFn (fun i : Fin n => r' (Fin.castAdd q i))))
              (List.ofFn (fun j : Fin q => r' (Fin.natAdd n j))) :=
            congrArg₂ g h1 (congrArg List.ofFn h2)
        _ = List.ofFn (fun i : Fin n => r' (Fin.castAdd q i)) := e2
    have hz : List.ofFn r = List.ofFn r' := by
      rw [ofFn_split r, ofFn_split r']
      exact congrArg₂ (· ++ ·) hL (congrArg List.ofFn h2)
    have hrr : r = r' := List.ofFn_injective hz
    subst hrr
    rfl
  unfold imageSize
  calc _ ≤ Nat.card (Set.range (fun s : Fin n → Bool => f (List.ofFn s)) × (Fin q → Bool)) :=
        Nat.card_le_card_of_injective _ key
    _ = Nat.card (Set.range (fun s : Fin n → Bool => f (List.ofFn s))) * 2 ^ q := by
        rw [Nat.card_prod]
        congr 1
        simp

lemma prob_eq_le {n q : ℕ} (f : List Bool → List Bool)
    (g : List Bool → List Bool → List Bool) :
    prob (n + q) (fun z => g (f (z.take n)) (z.drop n) = z.take n) ≤
      (imageSize f n : ℝ) / 2 ^ n := by
  have hc := card_eq_le (n := n) (q := q) f g
  have hc' : (Nat.card {r : Fin (n + q) → Bool //
        g (f ((List.ofFn r).take n)) ((List.ofFn r).drop n) = (List.ofFn r).take n} : ℝ) ≤
      (imageSize f n : ℝ) * 2 ^ q := by exact_mod_cast hc
  have h2 : (0 : ℝ) < 2 ^ (n + q) := by positivity
  have e : (imageSize f n : ℝ) / 2 ^ n = (imageSize f n : ℝ) * 2 ^ q / 2 ^ (n + q) := by
    rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero q (two_ne_zero : (2:ℝ) ≠ 0))]
  rw [e]
  unfold prob
  exact div_le_div_of_nonneg_right hc' h2.le

lemma card_le_add {m : ℕ} (P Q R : List Bool → Prop) (h : ∀ z, P z → Q z ∨ R z) :
    Nat.card {r : Fin m → Bool // P (List.ofFn r)} ≤
      Nat.card {r : Fin m → Bool // Q (List.ofFn r)} +
        Nat.card {r : Fin m → Bool // R (List.ofFn r)} := by
  classical
  have e : ∀ S : List Bool → Prop, Nat.card {r : Fin m → Bool // S (List.ofFn r)} =
      (Finset.univ.filter (fun r : Fin m → Bool => S (List.ofFn r))).card := by
    intro S
    rw [Nat.card_eq_fintype_card]
    first
    | exact Fintype.card_subtype _
    | rw [Fintype.card_subtype]
    | simp [Fintype.card_subtype]
  rw [e P, e Q, e R]
  calc (Finset.univ.filter (fun r : Fin m → Bool => P (List.ofFn r))).card
      ≤ (Finset.univ.filter (fun r : Fin m → Bool => Q (List.ofFn r)) ∪
          Finset.univ.filter (fun r : Fin m → Bool => R (List.ofFn r))).card := by
        apply Finset.card_le_card
        intro r hr
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact h _ hr
    _ ≤ _ := Finset.card_union_le _ _

lemma prob_le_add (m : ℕ) (P Q R : List Bool → Prop) (h : ∀ z, P z → Q z ∨ R z) :
    prob m P ≤ prob m Q + prob m R := by
  have hc := card_le_add (m := m) P Q R h
  have hc' : (Nat.card {r : Fin m → Bool // P (List.ofFn r)} : ℝ) ≤
      (Nat.card {r : Fin m → Bool // Q (List.ofFn r)} : ℝ) +
        (Nat.card {r : Fin m → Bool // R (List.ofFn r)} : ℝ) := by exact_mod_cast hc
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  unfold prob
  rw [← add_div]
  exact div_le_div_of_nonneg_right hc' h2.le

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  obtain ⟨_, hno⟩ := hH
  unfold Result
  intro F hF
  have hA : ¬ (∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
      ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
        prob (n + q.eval n) (fun z =>
          F [A [unary n, F [z.take n], z.drop n]] = F [z.take n]) < 1 / (n : ℝ) ^ c) := by
    intro h
    have hO : IsOneWay (fun x => F [x]) := by
      unfold IsOneWay
      refine ⟨⟨F, hF, fun _ => rfl⟩, ?_⟩
      exact h
    exact hno ⟨_, hO⟩
  push_neg at hA
  obtain ⟨A, q, hAp, c, hc⟩ := hA
  refine ⟨A, q, c, hAp, fun N => ?_⟩
  obtain ⟨n, hN, hn, hp⟩ := hc N
  refine ⟨n, hN, hn, ?_⟩
  have h1 : prob (n + q.eval n)
        (fun z => F [A [unary n, F [z.take n], z.drop n]] = F [z.take n]) ≤
      prob (n + q.eval n) (fun z => F [A [unary n, F [z.take n], z.drop n]] = F [z.take n] ∧
        A [unary n, F [z.take n], z.drop n] ≠ z.take n) +
      prob (n + q.eval n) (fun z => A [unary n, F [z.take n], z.drop n] = z.take n) := by
    apply prob_le_add
    intro z hz
    by_cases e : A [unary n, F [z.take n], z.drop n] = z.take n
    · exact Or.inr e
    · exact Or.inl ⟨hz, e⟩
  have h2 : prob (n + q.eval n) (fun z => A [unary n, F [z.take n], z.drop n] = z.take n) ≤
      (imageSize (fun x => F [x]) n : ℝ) / 2 ^ n :=
    prob_eq_le (n := n) (q := q.eval n) (fun x => F [x]) (fun v y => A [unary n, v, y])
  linarith
