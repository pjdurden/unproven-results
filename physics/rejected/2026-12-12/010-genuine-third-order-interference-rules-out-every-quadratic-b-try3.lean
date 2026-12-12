-- @@ Hyp
/-- A finite multi-path ("multi-slit") interference experiment, described only
through its observed detection statistics.

* `nPaths`: number of paths (slits) through which a particle can travel.
* `nOut`: number of detector outcomes (detector pixels).
* `prob S o`: the probability that one emitted particle is recorded at outcome `o`
  when exactly the slits in `S` are open. This is the quantum measure of the
  event "the particle went through `S` and landed at `o`". It is not normalised
  for each configuration, because blocked slits absorb particles.

The fields are only kinematic modelling assumptions. No probability rule
(squared amplitudes or anything else) is assumed, so the answer to whether
irreducible three-path interference exists is left open. -/
structure World : Type where
  nPaths : ℕ
  nOut : ℕ
  prob : Finset (Fin nPaths) → Fin nOut → ℝ
  /-- probabilities are nonnegative -/
  nonneg : ∀ S o, 0 ≤ prob S o
  /-- with every slit closed, nothing reaches the detector -/
  blocked : ∀ o, prob ∅ o = 0
  /-- at most one detection per emitted particle -/
  subnormalized : ∀ S, ∑ o, prob S o ≤ 1

/-- Sorkin's second-order interference term (ordinary two-path interference). -/
def I2 (w : World) (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  w.prob (A ∪ B) o - w.prob A o - w.prob B o

/-- Sorkin's third-order interference term. It is identically zero (on disjoint
path sets) in every theory where probability is the squared modulus of a sum of
amplitudes (the Born rule), i.e. in quantum theory. -/
def I3 (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  w.prob (A ∪ B ∪ C) o - w.prob (A ∪ B) o - w.prob (B ∪ C) o - w.prob (A ∪ C) o
    + w.prob A o + w.prob B o + w.prob C o

/-- The claim of genuine third-order interference (Sorkin 1994): in this world,
some three mutually disjoint sets of paths interfere in a way that cannot be
reduced to pairwise interference. That is, Sorkin's third-order term is nonzero
at some detector outcome. -/
def Hypothesis (w : World) : Prop :=
  ∃ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    Disjoint A B ∧ Disjoint B C ∧ Disjoint A C ∧ I3 w A B C o ≠ 0

/-- Detection statistics of a toy three-slit world: a click only when all three
slits are open. -/
def p3 (S : Finset (Fin 3)) (_ : Fin 1) : ℝ := if S = Finset.univ then 1 else 0

lemma p3_I3 :
    p3 ({0} ∪ {1} ∪ {2}) 0 - p3 ({0} ∪ {1}) 0 - p3 ({1} ∪ {2}) 0 - p3 ({0} ∪ {2}) 0
      + p3 {0} 0 + p3 {1} 0 + p3 {2} 0 = 1 := by
  have h1 : ({0} ∪ {1} ∪ {2} : Finset (Fin 3)) = Finset.univ := by decide
  have h2 : ({0} ∪ {1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h3 : ({1} ∪ {2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h4 : ({0} ∪ {2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h5 : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h6 : ({1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h7 : ({2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  unfold p3
  simp only [h1, h2, h3, h4, h5, h6, h7, if_true, if_false]
  norm_num

/-- A post-quantum toy world. -/
def w3 : World where
  nPaths := 3
  nOut := 1
  prob := p3
  nonneg := by
    intro S o
    unfold p3
    split_ifs <;> norm_num
  blocked := by
    intro o
    have h : (∅ : Finset (Fin 3)) ≠ Finset.univ := by decide
    unfold p3
    simp only [h, if_false]
  subnormalized := by
    intro S
    rw [Fin.sum_univ_one]
    unfold p3
    split_ifs <;> norm_num

lemma w3_I3 :
    I3 w3 ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
      (0 : Fin 1) = 1 := p3_I3

lemma d01 : Disjoint ({0} : Finset (Fin 3)) {1} := by simp
lemma d12 : Disjoint ({1} : Finset (Fin 3)) {2} := by simp
lemma d02 : Disjoint ({0} : Finset (Fin 3)) {2} := by simp

theorem sat : ∃ w, Hypothesis w :=
  ⟨w3, ({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)), ({2} : Finset (Fin 3)),
    (0 : Fin 1), d01, d12, d02, ne_of_eq_of_ne w3_I3 one_ne_zero⟩

/-- A world where no particle is ever detected, so it has no interference of any order. -/
def w0 : World where
  nPaths := 3
  nOut := 1
  prob := fun _ _ => 0
  nonneg := fun _ _ => le_refl 0
  blocked := fun _ => rfl
  subnormalized := by intro S; simp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨w0, ?_⟩
  rintro ⟨A, B, C, o, -, -, -, h⟩
  apply h
  simp [I3, w0]

-- @@ Stmt
/-- Cross sum of a path kernel `D` over path sets `X` and `Y` at outcome `o`. -/
def pairSum {n m : ℕ} (D : Fin m → Fin n → Fin n → ℝ) (o : Fin m)
    (X Y : Finset (Fin n)) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, D o i j

/-- The statistics of `w` come from the quadratic (decoherence-functional / Born-type)
rule with kernel `D`: `prob S o = Σ_{i,j ∈ S} D o i j`. -/
def QuadraticModel (w : World) (D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ) : Prop :=
  ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut), w.prob S o = pairSum D o S S

/-- No quadratic rule of any kind (pure or mixed Born rule, any decoherence functional,
even a non-positive one) reproduces the detection statistics of `w`. -/
def Result (w : World) : Prop :=
  ∀ D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ, ¬ QuadraticModel w D

-- @@ Proof
lemma pairSum_union_left {n m : ℕ} (D : Fin m → Fin n → Fin n → ℝ) (o : Fin m)
    {X Y : Finset (Fin n)} (Z : Finset (Fin n)) (h : Disjoint X Y) :
    pairSum D o (X ∪ Y) Z = pairSum D o X Z + pairSum D o Y Z := by
  unfold pairSum
  exact Finset.sum_union h

lemma pairSum_union_right {n m : ℕ} (D : Fin m → Fin n → Fin n → ℝ) (o : Fin m)
    {X Y : Finset (Fin n)} (Z : Finset (Fin n)) (h : Disjoint X Y) :
    pairSum D o Z (X ∪ Y) = pairSum D o Z X + pairSum D o Z Y := by
  unfold pairSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_union h

lemma diag_union {n m : ℕ} (D : Fin m → Fin n → Fin n → ℝ) (o : Fin m)
    {X Y : Finset (Fin n)} (h : Disjoint X Y) :
    pairSum D o (X ∪ Y) (X ∪ Y)
      = pairSum D o X X + pairSum D o Y Y + pairSum D o X Y + pairSum D o Y X := by
  rw [pairSum_union_left D o (X ∪ Y) h, pairSum_union_right D o X h,
    pairSum_union_right D o Y h]
  ring

lemma quad_I3_zero {n m : ℕ} (D : Fin m → Fin n → Fin n → ℝ) (o : Fin m)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hBC : Disjoint B C)
    (hAC : Disjoint A C) :
    pairSum D o (A ∪ B ∪ C) (A ∪ B ∪ C) - pairSum D o (A ∪ B) (A ∪ B)
      - pairSum D o (B ∪ C) (B ∪ C) - pairSum D o (A ∪ C) (A ∪ C)
      + pairSum D o A A + pairSum D o B B + pairSum D o C C = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  rw [diag_union D o hABC, diag_union D o hAB, diag_union D o hBC, diag_union D o hAC,
    pairSum_union_left D o C hAB, pairSum_union_right D o C hAB]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨A, B, C, o, hAB, hBC, hAC, h⟩ := hw
  unfold Result
  intro D hD
  unfold QuadraticModel at hD
  apply h
  unfold I3
  rw [hD (A ∪ B ∪ C) o, hD (A ∪ B) o, hD (B ∪ C) o, hD (A ∪ C) o, hD A o, hD B o,
    hD C o]
  exact quad_I3_zero D o hAB hBC hAC

/-- Equal-amplitude quantum three-slit statistics: `prob S = (|S|/3)^2`. -/
def pq (S : Finset (Fin 3)) (_ : Fin 1) : ℝ := ((S.card : ℝ) / 3) ^ 2

/-- An ordinary quantum (Born-rule) three-slit world. -/
def wq : World where
  nPaths := 3
  nOut := 1
  prob := pq
  nonneg := by
    intro S o
    unfold pq
    positivity
  blocked := by
    intro o
    simp [pq]
  subnormalized := by
    intro S
    rw [Fin.sum_univ_one]
    unfold pq
    have h1 : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    have h2 : (S.card : ℝ) ≤ 3 := by exact_mod_cast h1
    have h3 : (S.card : ℝ) / 3 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      exact h2
    have h4 : 0 ≤ (S.card : ℝ) / 3 := by positivity
    nlinarith

lemma pq_quad (T : Finset (Fin 3)) (o : Fin 1) :
    pq T o = ∑ i ∈ T, ∑ j ∈ T, (1 / 9 : ℝ) := by
  unfold pq
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wq, ?_⟩
  intro h
  unfold Result at h
  apply h (fun _ _ _ => (1 / 9 : ℝ))
  unfold QuadraticModel
  intro S o
  first
    | exact pq_quad S o
    | (show pq (S : Finset (Fin 3)) o = ∑ i ∈ (S : Finset (Fin 3)), ∑ j ∈ (S : Finset (Fin 3)), (1 / 9 : ℝ)
       first | ring | (ring_nf; rfl) | (simp only [Finset.sum_const, nsmul_eq_mul, pq]; ring))
