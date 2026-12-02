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
/-- No polynomial-time randomized algorithm `B` (given `x`, `1^n`, `1^k` and `q(n+k)`
random coins) answers `x ∈ L` correctly with probability above `3/4` on every instance of
length at most `g n`. -/
def WorstCaseHard (L : Set (List Bool)) (g : ℕ → ℕ) : Prop :=
  ∀ (B : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime B →
    ∃ n k : ℕ, 1 ≤ k ∧ ∃ x : List Bool, x.length ≤ g n ∧
      (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r => B [x, unary n, unary k, r] ≠ answer L x)

def Result : Prop :=
  ∃ L : Set (List Bool), InNP L ∧ ∃ g : ℕ → ℕ, WorstCaseHard L g

-- @@ Proof
lemma prob_mono {M : ℕ} {P Q : List Bool → Prop}
    (h : ∀ x : List Bool, x.length = M → P x → Q x) : prob M P ≤ prob M Q := by
  unfold prob
  have hc : Nat.card {r : Fin M → Bool // P (List.ofFn r)} ≤
      Nat.card {r : Fin M → Bool // Q (List.ofFn r)} :=
    Nat.card_le_card_of_injective
      (fun r => (⟨r.1, h _ (by simp) r.2⟩ : {r : Fin M → Bool // Q (List.ofFn r)}))
      (by
        intro a b hab
        apply Subtype.ext
        have := congrArg Subtype.val hab
        exact this)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma prob_false_le (M k : ℕ) : prob M (fun _ => False) ≤ 1 / (k : ℝ) := by
  unfold prob
  rw [Nat.card_eq_zero.mpr (Or.inl ⟨fun x => x.2⟩)]
  simp only [Nat.cast_zero, zero_div]
  positivity

lemma exists_ofFn (s : List Bool) (M : ℕ) (h : s.length = M) :
    ∃ r : Fin M → Bool, List.ofFn r = s := by
  subst h
  exact ⟨s.get, by simp⟩

theorem main : Hypothesis → Result := by
  intro hyp
  obtain ⟨⟨L, S, m, hNP, -, hAvg⟩, -⟩ := hyp
  unfold Result WorstCaseHard
  refine ⟨L, hNP, fun n => (Finset.univ : Finset (Fin (m.eval n) → Bool)).sup
    (fun r => (S [unary n, List.ofFn r]).length), ?_⟩
  intro B q hB
  by_contra hcon
  have hlt : ∀ n k : ℕ, 1 ≤ k → ∀ s : List Bool, s.length = m.eval n →
      prob (q.eval (n + k)) (fun r =>
        B [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s])) < 1 / 4 := by
    intro n k hk s hs
    have hlen : (S [unary n, s]).length ≤
        (Finset.univ : Finset (Fin (m.eval n) → Bool)).sup
          (fun r => (S [unary n, List.ofFn r]).length) := by
      obtain ⟨r, rfl⟩ := exists_ofFn s (m.eval n) hs
      exact Finset.le_sup (f := fun r : Fin (m.eval n) → Bool =>
        (S [unary n, List.ofFn r]).length) (Finset.mem_univ r)
    by_contra hge
    push_neg at hge
    exact hcon ⟨n, k, hk, S [unary n, s], hlen, hge⟩
  apply hAvg
  unfold InAvgBPP
  refine ⟨B, q, hB, fun n k hk => ⟨?_, ?_⟩⟩
  · intro s hs
    refine le_trans (prob_mono ?_) (hlt n k hk s hs).le
    intro r _ h
    exact h.1
  · refine le_trans (prob_mono (Q := fun _ => False) ?_) (prob_false_le _ k)
    intro s hs hge
    have h1 : prob (q.eval (n + k)) (fun r =>
          B [S [unary n, s], unary n, unary k, r] = []) ≤
        prob (q.eval (n + k)) (fun r =>
          B [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s])) := by
      apply prob_mono
      intro r _ h heq
      have : ([] : List Bool) = answer L (S [unary n, s]) := h.symm.trans heq
      simp [answer] at this
    have hge' : (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r =>
          B [S [unary n, s], unary n, unary k, r] = []) := hge
    linarith [hlt n k hk s hs]
