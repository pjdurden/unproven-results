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
/-- `G` is a planted sampler for the verifier `V` with witness bound `p`: every seed `r`
is a length-bounded accepted witness for the instance `G [r]` it generates. -/
def PlantedFor (V : List (List Bool) → List Bool) (p : Polynomial ℕ)
    (G : List (List Bool) → List Bool) : Prop :=
  ∀ r : List Bool, r.length ≤ p.eval (G [r]).length ∧ V [G [r], r] = [true]

/-- Some probabilistic polynomial-time solver, given `1^n` and the instance generated from
a uniform seed of length `n`, outputs a witness accepted by `V` with probability at least
`1/n^c`, for infinitely many `n`. -/
def SolvedInfinitelyOften (V G : List (List Bool) → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
        V [G [z.take n], A [unary n, G [z.take n], z.drop n]] = [true])

/-- Some NP language is hard on average under a samplable distribution, yet every
polynomial-time planted sampler for any of its verifiers is solved with noticeable
probability infinitely often. -/
def Result : Prop :=
  ∃ L : Set (List Bool), InNP L ∧
    (∃ (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
      PolyTime S ∧ ¬ InAvgBPP L S m) ∧
    ∀ (V : List (List Bool) → List Bool) (p : Polynomial ℕ), PolyTime V →
      (∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V [x, w] = [true]) →
      ∀ G : List (List Bool) → List Bool, PolyTime G → PlantedFor V p G →
        SolvedInfinitelyOften V G

-- @@ Proof
theorem prob_mono {m : ℕ} {P Q : List Bool → Prop} (h : ∀ l, P l → Q l) :
    prob m P ≤ prob m Q := by
  have hc : Nat.card {r : Fin m → Bool // P (List.ofFn r)} ≤
      Nat.card {r : Fin m → Bool // Q (List.ofFn r)} :=
    Nat.card_mono (s := {r : Fin m → Bool | P (List.ofFn r)})
      (t := {r : Fin m → Bool | Q (List.ofFn r)}) (Set.toFinite _)
      (fun r hr => h (List.ofFn r) hr)
  have hc' : (Nat.card {r : Fin m → Bool // P (List.ofFn r)} : ℝ) ≤
      Nat.card {r : Fin m → Bool // Q (List.ofFn r)} := by exact_mod_cast hc
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  unfold prob
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hc' (inv_nonneg.mpr h2)

theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis NPHardOnAverage at h
  obtain ⟨⟨L, S, m, hNP, hS, hHard⟩, hNo⟩ := h
  unfold Result
  refine ⟨L, hNP, ⟨S, m, hS, hHard⟩, ?_⟩
  intro V p _hV _hVL G hG hPl
  have hnot : ¬ IsOneWay (fun x => G [x]) := fun h' => hNo ⟨_, h'⟩
  have hF : ∃ F : List (List Bool) → List Bool,
      PolyTime F ∧ ∀ x, F [x] = (fun x => G [x]) x :=
    ⟨G, hG, fun _ => rfl⟩
  unfold IsOneWay at hnot
  push_neg at hnot
  obtain ⟨A, q, hA, c, hc⟩ := hnot hF
  unfold SolvedInfinitelyOften
  refine ⟨A, q, c, hA, fun N => ?_⟩
  obtain ⟨n, hNn, hn1, hprob⟩ := hc N
  refine ⟨n, hNn, hn1, le_trans hprob (prob_mono ?_)⟩
  intro z hz
  have hz' : G [A [unary n, G [z.take n], z.drop n]] = G [z.take n] := hz
  show V [G [z.take n], A [unary n, G [z.take n], z.drop n]] = [true]
  have hw := (hPl (A [unary n, G [z.take n], z.drop n])).2
  rw [hz'] at hw
  exact hw
