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
/-- `G` doubles the length of its input. -/
def LengthDoubling (G : List Bool → List Bool) : Prop :=
  ∀ x : List Bool, (G x).length = 2 * x.length

/-- Probability that the search `A` finds a `G`-preimage of `G x`, for uniform `x` of length `n`. -/
def realHit (G : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (q : Polynomial ℕ) (n : ℕ) : ℝ :=
  prob (n + q.eval n) (fun z => G (A [unary n, G (z.take n), z.drop n]) = G (z.take n))

/-- Probability that the search `A` finds a `G`-preimage of a uniform `y` of length `2n`. -/
def randHit (G : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (q : Polynomial ℕ) (n : ℕ) : ℝ :=
  prob (2 * n + q.eval n)
    (fun z => G (A [unary n, z.take (2 * n), z.drop (2 * n)]) = z.take (2 * n))

/-- Every polynomial-time length-doubling map is distinguished from random by a
polynomial-time preimage search, with advantage at least `1/n^c - 2^(-n)` infinitely often. -/
def NoGeneratorFoolsPreimageSearch : Prop :=
  ∀ G : List Bool → List Bool,
    (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = G x) →
    LengthDoubling G →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧ ∃ c : ℕ,
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        1 / (n : ℝ) ^ c - 1 / (2 : ℝ) ^ n ≤ realHit G A q n - randHit G A q n

def Result : Prop := NPHardOnAverage ∧ NoGeneratorFoolsPreimageSearch

-- @@ Proof
theorem getD_ext : ∀ (l1 l2 : List Bool), l1.length = l2.length →
    (∀ i, i < l1.length → l1.getD i false = l2.getD i false) → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by
    simp only [List.length_nil, List.length_cons] at h
    omega
  | _ :: _, [], h, _ => by
    simp only [List.length_nil, List.length_cons] at h
    omega
  | a :: l1, b :: l2, h, hd => by
    have hab : a = b := by
      simpa using hd 0 (by simp only [List.length_cons]; omega)
    have hrest : l1 = l2 := getD_ext l1 l2
      (by simp only [List.length_cons] at h; omega)
      (fun i hi => by
        simpa using hd (i + 1) (by simp only [List.length_cons]; omega))
    rw [hab, hrest]

def wOut (A : List (List Bool) → List Bool) (k : List Bool) (n : ℕ) (l : List Bool) :
    List Bool :=
  A [k, l.take (2 * n), l.drop (2 * n)]

abbrev HitSet (n Q : ℕ) (G : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (k : List Bool) : Type :=
  {r : Fin (2 * n + Q) → Bool // G (wOut A k n (List.ofFn r)) = (List.ofFn r).take (2 * n)}

def hitCode (n Q : ℕ) (G : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (k : List Bool) (r : HitSet n Q G A k) : (Fin n → Bool) × (Fin Q → Bool) :=
  (fun i => (wOut A k n (List.ofFn r.1)).getD i.1 false, fun j => r.1 (Fin.natAdd (2 * n) j))

theorem card_bound (n Q : ℕ) (G : List Bool → List Bool) (hG : LengthDoubling G)
    (A : List (List Bool) → List Bool) (k : List Bool) :
    Nat.card (HitSet n Q G A k) ≤ 2 ^ n * 2 ^ Q := by
  have hsplit : ∀ r : Fin (2 * n + Q) → Bool, List.ofFn r =
      List.ofFn (fun i : Fin (2 * n) => r (Fin.castAdd Q i)) ++
        List.ofFn (fun j : Fin Q => r (Fin.natAdd (2 * n) j)) := by
    intro r
    first
      | exact List.ofFn_add
      | simp [List.ofFn_add]
  have htake : ∀ r : Fin (2 * n + Q) → Bool, (List.ofFn r).take (2 * n) =
      List.ofFn (fun i : Fin (2 * n) => r (Fin.castAdd Q i)) := by
    intro r
    rw [hsplit r]
    have hl : (List.ofFn (fun i : Fin (2 * n) => r (Fin.castAdd Q i))).length = 2 * n := by
      simp
    first
      | exact List.take_left' hl
      | (rw [List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le])
      | simp [List.take_append_eq_append_take, hl]
      | simp [hl]
  have hlen : ∀ r : Fin (2 * n + Q) → Bool,
      G (wOut A k n (List.ofFn r)) = (List.ofFn r).take (2 * n) →
      (wOut A k n (List.ofFn r)).length = n := by
    intro r h
    have e1 := congrArg List.length h
    rw [hG, htake r, List.length_ofFn] at e1
    omega
  have hinj : Function.Injective (hitCode n Q G A k) := by
    rintro ⟨r1, h1⟩ ⟨r2, h2⟩ heq
    have hw : (fun i : Fin n => (wOut A k n (List.ofFn r1)).getD i.1 false) =
        (fun i : Fin n => (wOut A k n (List.ofFn r2)).getD i.1 false) :=
      congrArg Prod.fst heq
    have hb : (fun j : Fin Q => r1 (Fin.natAdd (2 * n) j)) =
        (fun j : Fin Q => r2 (Fin.natAdd (2 * n) j)) :=
      congrArg Prod.snd heq
    have hl1 := hlen r1 h1
    have hl2 := hlen r2 h2
    have hW : wOut A k n (List.ofFn r1) = wOut A k n (List.ofFn r2) :=
      getD_ext (wOut A k n (List.ofFn r1)) (wOut A k n (List.ofFn r2))
        (by rw [hl1, hl2])
        (fun i hi => congrFun hw ⟨i, by omega⟩)
    have hpre : List.ofFn (fun i : Fin (2 * n) => r1 (Fin.castAdd Q i)) =
        List.ofFn (fun i : Fin (2 * n) => r2 (Fin.castAdd Q i)) := by
      rw [← htake r1, ← htake r2, ← h1, ← h2, hW]
    have hsuf : List.ofFn (fun j : Fin Q => r1 (Fin.natAdd (2 * n) j)) =
        List.ofFn (fun j : Fin Q => r2 (Fin.natAdd (2 * n) j)) :=
      congrArg List.ofFn hb
    have hall : List.ofFn r1 = List.ofFn r2 := by
      rw [hsplit r1, hsplit r2, hpre, hsuf]
    have hr : r1 = r2 := by
      first
        | exact List.ofFn_injective hall
        | exact List.ofFn_inj.mp hall
    subst hr
    rfl
  have hcard := Nat.card_le_card_of_injective (hitCode n Q G A k) hinj
  have hfin : Nat.card ((Fin n → Bool) × (Fin Q → Bool)) = 2 ^ n * 2 ^ Q := by
    first
      | simp
      | (rw [Nat.card_eq_fintype_card]; simp [Fintype.card_prod, Fintype.card_fun])
  rw [hfin] at hcard
  exact hcard

theorem randHit_le (G : List Bool → List Bool) (hG : LengthDoubling G)
    (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (n : ℕ) :
    randHit G A q n ≤ 1 / 2 ^ n := by
  have h := card_bound n (q.eval n) G hG A (unary n)
  have h' : (Nat.card (HitSet n (q.eval n) G A (unary n)) : ℝ) ≤
      (2 : ℝ) ^ n * 2 ^ (q.eval n) := by
    exact_mod_cast h
  have e : randHit G A q n =
      (Nat.card (HitSet n (q.eval n) G A (unary n)) : ℝ) / 2 ^ (2 * n + q.eval n) := rfl
  rw [e]
  calc (Nat.card (HitSet n (q.eval n) G A (unary n)) : ℝ) / 2 ^ (2 * n + q.eval n)
      ≤ ((2 : ℝ) ^ n * 2 ^ (q.eval n)) / 2 ^ (2 * n + q.eval n) := by
        first
          | gcongr
          | exact div_le_div_of_nonneg_right h' (by positivity)
    _ = 1 / 2 ^ n := by
        first
          | (rw [div_eq_div_iff (by positivity) (by positivity)]; ring)
          | (field_simp; ring)
          | field_simp
          | (rw [pow_add, two_mul, pow_add]; field_simp)

theorem main : Hypothesis → Result := by
  intro hyp
  obtain ⟨hHard, hNo⟩ := hyp
  refine And.intro hHard ?_
  unfold NoGeneratorFoolsPreimageSearch
  intro G hG hLD
  have hnot : ¬ IsOneWay G := fun h => hNo ⟨G, h⟩
  have h2 : ¬ ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
      ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
        prob (n + q.eval n) (fun z =>
          G (A [unary n, G (z.take n), z.drop n]) = G (z.take n)) < 1 / (n : ℝ) ^ c :=
    fun h => hnot (And.intro hG h)
  push_neg at h2
  obtain ⟨A, q, hA, c, hc⟩ := h2
  refine ⟨A, q, hA, c, fun N => ?_⟩
  obtain ⟨n, hn, hn1, hp⟩ := hc N
  refine ⟨n, hn, hn1, ?_⟩
  have hr := randHit_le G hLD A q n
  have hreal : realHit G A q n = prob (n + q.eval n) (fun z =>
      G (A [unary n, G (z.take n), z.drop n]) = G (z.take n)) := rfl
  rw [hreal]
  linarith
