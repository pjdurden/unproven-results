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
def imageCount (f : List Bool → List Bool) (n : ℕ) : ℕ :=
  Nat.card (Set.range (fun x : Fin n → Bool => f (List.ofFn x)))

/-- Every polynomial-time map admits a polynomial-time second-preimage finder that, for
infinitely many `n`, succeeds on uniform `x` of length `n` with probability at least
`1/n^c` minus the image density of `f` on length `n`. -/
def Result : Prop :=
  ∀ f : List Bool → List Bool,
    (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧ ∃ c : ℕ,
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c - (imageCount f n : ℝ) / 2 ^ n ≤
          prob (n + q.eval n) (fun z =>
            f (A [unary n, f (z.take n), z.drop n]) = f (z.take n) ∧
            A [unary n, f (z.take n), z.drop n] ≠ z.take n)

-- @@ Proof
theorem take_ofFn_eq (n Q : ℕ) (z : Fin (n + Q) → Bool) :
    (List.ofFn z).take n = List.ofFn (fun i : Fin n => z (Fin.castAdd Q i)) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    omega
  · intro i h1 h2
    simp [List.getElem_take, List.getElem_ofFn]

theorem drop_ofFn_eq (n Q : ℕ) (z : Fin (n + Q) → Bool) :
    (List.ofFn z).drop n = List.ofFn (fun j : Fin Q => z (Fin.natAdd n j)) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_ofFn]
    omega
  · intro i h1 h2
    simp [List.getElem_drop, List.getElem_ofFn]

theorem card_self_hit (f : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (n Q : ℕ) :
    Nat.card {z : Fin (n + Q) → Bool //
      A [unary n, f ((List.ofFn z).take n), (List.ofFn z).drop n] = (List.ofFn z).take n}
      ≤ Nat.card (Set.range (fun x : Fin n → Bool => f (List.ofFn x))) * 2 ^ Q := by
  let g : {z : Fin (n + Q) → Bool //
      A [unary n, f ((List.ofFn z).take n), (List.ofFn z).drop n] = (List.ofFn z).take n} →
      (Set.range (fun x : Fin n → Bool => f (List.ofFn x))) × (Fin Q → Bool) :=
    fun z => (⟨f ((List.ofFn z.1).take n),
      Set.mem_range.mpr ⟨fun i => z.1 (Fin.castAdd Q i), by rw [take_ofFn_eq]⟩⟩,
      fun j => z.1 (Fin.natAdd n j))
  have hg : Function.Injective g := by
    intro a b hab
    have h1 : f ((List.ofFn a.1).take n) = f ((List.ofFn b.1).take n) :=
      congrArg Subtype.val (congrArg Prod.fst hab)
    have h2 : (fun j : Fin Q => a.1 (Fin.natAdd n j)) = (fun j => b.1 (Fin.natAdd n j)) :=
      congrArg Prod.snd hab
    have hd : (List.ofFn a.1).drop n = (List.ofFn b.1).drop n := by
      rw [drop_ofFn_eq, drop_ofFn_eq, h2]
    have ht : (List.ofFn a.1).take n = (List.ofFn b.1).take n := by
      calc (List.ofFn a.1).take n
          = A [unary n, f ((List.ofFn a.1).take n), (List.ofFn a.1).drop n] := a.2.symm
        _ = A [unary n, f ((List.ofFn b.1).take n), (List.ofFn b.1).drop n] := by
            rw [h1, hd]
        _ = (List.ofFn b.1).take n := b.2
    apply Subtype.ext
    apply List.ofFn_injective
    calc List.ofFn a.1 = (List.ofFn a.1).take n ++ (List.ofFn a.1).drop n :=
          (List.take_append_drop n _).symm
      _ = (List.ofFn b.1).take n ++ (List.ofFn b.1).drop n := by rw [ht, hd]
      _ = List.ofFn b.1 := List.take_append_drop n _
  have hc : Nat.card (Fin Q → Bool) = 2 ^ Q := by
    rw [Nat.card_eq_fintype_card]
    simp
  have key : Nat.card {z : Fin (n + Q) → Bool //
      A [unary n, f ((List.ofFn z).take n), (List.ofFn z).drop n] = (List.ofFn z).take n}
      ≤ Nat.card ((Set.range (fun x : Fin n → Bool => f (List.ofFn x))) × (Fin Q → Bool)) :=
    Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, hc] at key
  exact key

theorem prob_self_hit (f : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (n Q : ℕ) :
    prob (n + Q) (fun z => A [unary n, f (z.take n), z.drop n] = z.take n) ≤
      (imageCount f n : ℝ) / 2 ^ n := by
  have h := card_self_hit f A n Q
  have h' : (Nat.card {z : Fin (n + Q) → Bool //
      A [unary n, f ((List.ofFn z).take n), (List.ofFn z).drop n] = (List.ofFn z).take n} : ℝ)
      ≤ (imageCount f n : ℝ) * 2 ^ Q := by
    unfold imageCount
    exact_mod_cast h
  unfold prob
  calc _ ≤ ((imageCount f n : ℝ) * 2 ^ Q) / 2 ^ (n + Q) :=
        div_le_div_of_nonneg_right h' (by positivity)
    _ = (imageCount f n : ℝ) / 2 ^ n := by
        rw [pow_add, mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ Q ≠ 0)]

theorem card_le_union (m : ℕ) (P Q R : List Bool → Prop) (h : ∀ l, P l → Q l ∨ R l) :
    Nat.card {r : Fin m → Bool // P (List.ofFn r)} ≤
      Nat.card {r : Fin m → Bool // Q (List.ofFn r)} +
        Nat.card {r : Fin m → Bool // R (List.ofFn r)} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc _ ≤ (Finset.univ.filter (fun r : Fin m → Bool => Q (List.ofFn r)) ∪
        Finset.univ.filter (fun r : Fin m → Bool => R (List.ofFn r))).card := by
        apply Finset.card_le_card
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hr ⊢
        exact h _ hr
    _ ≤ _ := Finset.card_union_le _ _

theorem prob_le_add (m : ℕ) (P Q R : List Bool → Prop) (h : ∀ l, P l → Q l ∨ R l) :
    prob m P ≤ prob m Q + prob m R := by
  have hc := card_le_union m P Q R h
  have hc' : (Nat.card {r : Fin m → Bool // P (List.ofFn r)} : ℝ) ≤
      (Nat.card {r : Fin m → Bool // Q (List.ofFn r)} : ℝ) +
        (Nat.card {r : Fin m → Bool // R (List.ofFn r)} : ℝ) := by
    exact_mod_cast hc
  unfold prob
  rw [← add_div]
  exact div_le_div_of_nonneg_right hc' (by positivity)

theorem main : Hypothesis → Result := by
  intro hH f hf
  have hH' : NPHardOnAverage ∧ ¬ ∃ g : List Bool → List Bool, IsOneWay g := hH
  have hnot : ¬ IsOneWay f := fun h => hH'.2 ⟨f, h⟩
  unfold IsOneWay at hnot
  push_neg at hnot
  obtain ⟨A, q, hA, c, hc⟩ := hnot hf
  refine ⟨A, q, hA, c, fun N => ?_⟩
  obtain ⟨n, hNn, hn1, hge⟩ := hc N
  refine ⟨n, hNn, hn1, ?_⟩
  have hU := prob_le_add (n + q.eval n)
    (fun z => f (A [unary n, f (z.take n), z.drop n]) = f (z.take n))
    (fun z => f (A [unary n, f (z.take n), z.drop n]) = f (z.take n) ∧
            A [unary n, f (z.take n), z.drop n] ≠ z.take n)
    (fun z => A [unary n, f (z.take n), z.drop n] = z.take n)
    (fun l hl => by
      by_cases hx : A [unary n, f (l.take n), l.drop n] = l.take n
      · exact Or.inr hx
      · exact Or.inl ⟨hl, hx⟩)
  have hE := prob_self_hit f A n (q.eval n)
  linarith
