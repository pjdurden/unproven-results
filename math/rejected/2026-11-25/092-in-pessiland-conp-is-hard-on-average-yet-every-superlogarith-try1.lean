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
/-- `G` is a polynomial-time generator with output length `len`, injective in the seed
length, whose stretch beats every multiple of the logarithm. -/
def IsGenerator (G : List Bool → List Bool) (len : ℕ → ℕ) : Prop :=
  (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = G x) ∧
  Function.Injective len ∧
  (∀ x, (G x).length = len x.length) ∧
  ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ c * 2 ^ n ≤ 2 ^ (len n)

/-- The seed-finding test: run `A` on `1^n`, `y` and the fixed coins `r`, and accept
when the string found is mapped by `G` to `y`. -/
def Accepts (G : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (n : ℕ) (r y : List Bool) : Prop :=
  G (A [unary n, y, r]) = y

def Result : Prop :=
  (∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP Lᶜ ∧ PolyTime S ∧ ¬ InAvgBPP L S m) ∧
  ∀ (G : List Bool → List Bool) (len : ℕ → ℕ), IsGenerator G len →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ r : List Bool, r.length = q.eval n ∧
        1 / (n : ℝ) ^ c ≤
          prob n (fun x => Accepts G A n r (G x)) -
            prob (len n) (fun y => Accepts G A n r y) ∧
        ∀ y : List Bool, y.length = len n → Accepts G A n r y →
          (A [unary n, y, r]).length = n

-- @@ Proof
def nb : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

theorem flipPoly {f : List (List Bool) → List Bool} (h : PolyTime f) :
    PolyTime (fun l => (f l).map not) := by
  obtain ⟨c⟩ := h
  refine ⟨{ tm := c.tm, inputAlphabet := c.inputAlphabet,
            outputAlphabet := c.outputAlphabet.trans nb,
            time := c.time, outputsFun := ?_ }⟩
  intro a
  have e : List.map (c.outputAlphabet.trans nb).invFun (id ((f a).map not)) =
      List.map c.outputAlphabet.invFun (id (f a)) := by
    show List.map _ (List.map not (f a)) = List.map _ (f a)
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  exact cast (congrArg (fun z => Turing.TM2OutputsInTime c.tm
    (List.map c.inputAlphabet.invFun (encodeTuple a)) (some z)
    (c.time.eval (encodeTuple a).length)) e.symm) (c.outputsFun a)

theorem mm (w : List Bool) : (w.map not).map not = w := by
  rw [List.map_map]
  have h : (not ∘ not) = (id : Bool → Bool) := by
    funext b
    cases b <;> rfl
  rw [h, List.map_id]

theorem answer_compl (L : Set (List Bool)) (x : List Bool) :
    answer Lᶜ x = (answer L x).map not := by
  have key : @decide (x ∈ Lᶜ) (Classical.propDecidable _) =
      not (@decide (x ∈ L) (Classical.propDecidable _)) := by
    by_cases h : x ∈ L
    · have h1 : @decide (x ∈ L) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) h
      have h2 : @decide (x ∈ Lᶜ) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) (fun h' => h' h)
      exact h2.trans (congrArg not h1).symm
    · have h1 : @decide (x ∈ L) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) h
      have h2 : @decide (x ∈ Lᶜ) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) h
      exact h2.trans (congrArg not h1).symm
  exact congrArg (fun b : Bool => [b]) key

theorem avgFlip {L : Set (List Bool)} {S : List (List Bool) → List Bool}
    {m : Polynomial ℕ} (h : InAvgBPP Lᶜ S m) : InAvgBPP L S m := by
  obtain ⟨A, q, hA, H⟩ := h
  refine ⟨fun l => (A l).map not, q, flipPoly hA, ?_⟩
  have e1 : ∀ v z : List Bool,
      (v.map not ≠ answer L z) = (v ≠ answer Lᶜ z) := by
    intro v z
    rw [answer_compl L z]
    apply propext
    constructor
    · intro h1 h2
      apply h1
      rw [h2, mm]
    · intro h1 h2
      apply h1
      rw [← h2, mm]
  have e2 : ∀ v : List Bool, (v.map not = []) = (v = []) := by
    intro v
    apply propext
    cases v <;> simp
  have e3 : ∀ v : List Bool, (v.map not ≠ []) = (v ≠ []) := by
    intro v
    apply propext
    cases v <;> simp
  intro n k hk
  simp only [e1, e2, e3]
  exact H n k hk

theorem takeFn (n Q : ℕ) (z : Fin (n + Q) → Bool) :
    (List.ofFn z).take n = List.ofFn (fun i : Fin n => z (Fin.castAdd Q i)) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn] <;> omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn] <;> rfl

theorem dropFn (n Q : ℕ) (z : Fin (n + Q) → Bool) :
    (List.ofFn z).drop n = List.ofFn (fun j : Fin Q => z (Fin.natAdd n j)) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_ofFn] <;> omega
  · intro i h1 h2
    simp only [List.getElem_drop, List.getElem_ofFn] <;> rfl

theorem fixCoins {n Q : ℕ} {a : ℝ} (R : List Bool → List Bool → Prop)
    (h : a ≤ prob (n + Q) (fun z => R (z.take n) (z.drop n))) :
    ∃ r : List Bool, r.length = Q ∧ a ≤ prob n (fun x => R x r) := by
  by_contra hcon
  have hlt : ∀ r : Fin Q → Bool,
      (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ) < a * 2 ^ n := by
    intro r
    by_contra hr
    apply hcon
    refine ⟨List.ofFn r, by simp, ?_⟩
    show a ≤ (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ) / 2 ^ n
    rw [le_div_iff₀ (by positivity)]
    exact not_lt.mp hr
  let g : {z : Fin (n + Q) → Bool // R ((List.ofFn z).take n) ((List.ofFn z).drop n)} →
      (Sigma fun r : Fin Q → Bool =>
        {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)}) :=
    fun z => ⟨fun j => z.1 (Fin.natAdd n j), ⟨fun i => z.1 (Fin.castAdd Q i), by
      have this : R ((List.ofFn z.1).take n) ((List.ofFn z.1).drop n) := z.2
      rw [takeFn, dropFn] at this
      exact this⟩⟩
  have hg : Function.Injective g := by
    intro z z' hz
    have h1 : (g z).1 = (g z').1 := congrArg Sigma.fst hz
    have h2 : (g z).2.1 = (g z').2.1 :=
      congrArg (fun t : (Sigma fun r : Fin Q → Bool =>
        {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)}) => t.2.1) hz
    apply Subtype.ext
    funext i
    induction i using Fin.addCases with
    | left j => exact congrFun h2 j
    | right j => exact congrFun h1 j
  have hc : Nat.card {z : Fin (n + Q) → Bool //
        R ((List.ofFn z).take n) ((List.ofFn z).drop n)} ≤
      ∑ r : Fin Q → Bool,
        Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} :=
    (Nat.card_le_card_of_injective g hg).trans (le_of_eq Nat.card_sigma)
  have hc' : (Nat.card {z : Fin (n + Q) → Bool //
        R ((List.ofFn z).take n) ((List.ofFn z).drop n)} : ℝ) ≤
      ∑ r : Fin Q → Bool,
        (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ) := by
    exact_mod_cast hc
  have hs : (∑ r : Fin Q → Bool,
        (Nat.card {x : Fin n → Bool // R (List.ofFn x) (List.ofFn r)} : ℝ)) <
      ∑ _r : Fin Q → Bool, a * 2 ^ n :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r _ => hlt r)
  have hcard : (∑ _r : Fin Q → Bool, a * 2 ^ n) = 2 ^ Q * (a * 2 ^ n) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp
  have h' : a ≤ (Nat.card {z : Fin (n + Q) → Bool //
        R ((List.ofFn z).take n) ((List.ofFn z).drop n)} : ℝ) / 2 ^ (n + Q) := h
  rw [le_div_iff₀ (by positivity)] at h'
  have e : a * 2 ^ (n + Q) = 2 ^ Q * (a * 2 ^ n) := by
    rw [pow_add]
    ring
  linarith

theorem listBack (l : List Bool) (n : ℕ) (h : l.length = n) :
    List.ofFn (fun i : Fin n => l.getD i.1 false) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_ofFn]
    first
      | exact List.getD_eq_getElem l false h2
      | simp [List.getD, h2]

theorem rareAccept {n k : ℕ} (G B : List Bool → List Bool)
    (hB : ∀ y : List Bool, y.length = k → G (B y) = y → (B y).length = n) :
    prob k (fun y => G (B y) = y) ≤ (2 : ℝ) ^ n / 2 ^ k := by
  let g : {y : Fin k → Bool // G (B (List.ofFn y)) = List.ofFn y} → (Fin n → Bool) :=
    fun y i => (B (List.ofFn y.1)).getD i.1 false
  have hg : Function.Injective g := by
    intro y y' hy
    have e1 : List.ofFn (g y) = B (List.ofFn y.1) :=
      listBack _ n (hB _ (by simp) y.2)
    have e2 : List.ofFn (g y') = B (List.ofFn y'.1) :=
      listBack _ n (hB _ (by simp) y'.2)
    have e3 : B (List.ofFn y.1) = B (List.ofFn y'.1) :=
      e1.symm.trans ((congrArg List.ofFn hy).trans e2)
    apply Subtype.ext
    apply List.ofFn_injective
    exact y.2.symm.trans ((congrArg G e3).trans y'.2)
  have e : Nat.card (Fin n → Bool) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card]
    simp
  have hc : Nat.card {y : Fin k → Bool // G (B (List.ofFn y)) = List.ofFn y} ≤ 2 ^ n :=
    (Nat.card_le_card_of_injective g hg).trans (le_of_eq e)
  have hc' : (Nat.card {y : Fin k → Bool // G (B (List.ofFn y)) = List.ofFn y} : ℝ) ≤
      2 ^ n := by
    exact_mod_cast hc
  show (Nat.card {y : Fin k → Bool // G (B (List.ofFn y)) = List.ofFn y} : ℝ) / 2 ^ k ≤
    (2 : ℝ) ^ n / 2 ^ k
  first
    | exact div_le_div_of_nonneg_right hc' (by positivity)
    | gcongr

theorem main : Hypothesis → Result := by
  rintro ⟨⟨L, S, m, hL, hS, hard⟩, hno⟩
  refine ⟨⟨Lᶜ, S, m, ?_, hS, fun h => hard (avgFlip h)⟩, ?_⟩
  · rw [compl_compl]
    exact hL
  intro G len hG
  obtain ⟨hF, hinj, hlen, hstr⟩ := hG
  have h2 : ¬ ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
      ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
        prob (n + q.eval n) (fun z =>
          G (A [unary n, G (z.take n), z.drop n]) = G (z.take n)) < 1 / (n : ℝ) ^ c :=
    fun h => hno ⟨G, hF, h⟩
  simp only [not_forall, not_exists, not_lt] at h2
  obtain ⟨A, q, hA, c, hinv⟩ := h2
  refine ⟨A, q, c + 1, hA, ?_⟩
  intro N
  obtain ⟨N0, hN0⟩ := hstr (c + 1)
  obtain ⟨n, hn, _, hp⟩ := hinv (N + N0 + 2)
  have hnN : N ≤ n := by omega
  have hnN0 : N0 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨r, hr, hX⟩ := fixCoins
    (fun x r => G (A [unary n, G x, r]) = G x) hp
  have hB : ∀ y : List Bool, y.length = len n → G (A [unary n, y, r]) = y →
      (A [unary n, y, r]).length = n := by
    intro y hy hGy
    apply hinj
    rw [← hlen, hGy, hy]
  refine ⟨n, hnN, r, hr, ?_, hB⟩
  have hX' : 1 / (n : ℝ) ^ c ≤ prob n (fun x => Accepts G A n r (G x)) := hX
  have hU : prob (len n) (fun y => Accepts G A n r y) ≤ (2 : ℝ) ^ n / 2 ^ (len n) :=
    rareAccept G (fun y => A [unary n, y, r]) hB
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hst : (n : ℝ) ^ (c + 1) * 2 ^ n ≤ 2 ^ (len n) := by
    exact_mod_cast hN0 n hnN0
  have hpc : (0 : ℝ) < (n : ℝ) ^ (c + 1) := pow_pos hn0 _
  have hpl : (0 : ℝ) < (2 : ℝ) ^ (len n) := by positivity
  have hsmall : (2 : ℝ) ^ n / 2 ^ (len n) ≤ 1 / (n : ℝ) ^ (c + 1) := by
    rw [div_le_div_iff₀ hpl hpc]
    linarith
  have ht : (0 : ℝ) ≤ 1 / (n : ℝ) ^ (c + 1) := by positivity
  have hmul : (n : ℝ) * (1 / (n : ℝ) ^ (c + 1)) = 1 / (n : ℝ) ^ c := by
    have hc0 : (n : ℝ) ^ c ≠ 0 := (pow_pos hn0 c).ne'
    have hc1 : (n : ℝ) ^ c * (n : ℝ) ≠ 0 := mul_ne_zero hc0 hn0.ne'
    rw [mul_one_div, pow_succ, div_eq_div_iff hc1 hc0]
    ring
  have htwo : 2 * (1 / (n : ℝ) ^ (c + 1)) ≤ (n : ℝ) * (1 / (n : ℝ) ^ (c + 1)) :=
    mul_le_mul_of_nonneg_right hn2R ht
  linarith
