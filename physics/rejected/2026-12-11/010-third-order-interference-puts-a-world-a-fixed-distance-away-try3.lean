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
/-- Prediction of a "pairwise" (grade-2, quantum-type) model with kernel `D`
for the configuration `S` at outcome `o`. Every quantum model, with any Hilbert
space, mixed state, POVM or decoherence, is of this form with
`D i j o = Re Tr(E_o P_i ρ P_j)`. -/
def pairPred {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (o : Fin m)
    (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, D i j o

/-- The world stays a fixed distance away from every pairwise (quantum-type) model:
some uniform margin `ε > 0` is beaten by every kernel at some slit configuration
and outcome. -/
def Result (w : World) : Prop :=
  ∃ ε > (0 : ℝ), ∀ D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ,
    ∃ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      ε ≤ |w.prob S o - pairPred D o S|

-- @@ Proof
def cr {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (o : Fin m)
    (X Y : Finset (Fin n)) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, D i j o

lemma pairPred_eq {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (o : Fin m)
    (S : Finset (Fin n)) : pairPred D o S = cr D o S S := rfl

lemma cr_union_left {n m : ℕ} {D : Fin n → Fin n → Fin m → ℝ} {o : Fin m}
    {X Y : Finset (Fin n)} (h : Disjoint X Y) (Z : Finset (Fin n)) :
    cr D o (X ∪ Y) Z = cr D o X Z + cr D o Y Z := by
  unfold cr
  exact Finset.sum_union h

lemma cr_union_right {n m : ℕ} {D : Fin n → Fin n → Fin m → ℝ} {o : Fin m}
    {X Y : Finset (Fin n)} (h : Disjoint X Y) (Z : Finset (Fin n)) :
    cr D o Z (X ∪ Y) = cr D o Z X + cr D o Z Y := by
  unfold cr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_union h)

lemma quad_I3 {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (o : Fin m)
    {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hBC : Disjoint B C)
    (hAC : Disjoint A C) :
    pairPred D o (A ∪ B ∪ C) - pairPred D o (A ∪ B) - pairPred D o (B ∪ C)
      - pairPred D o (A ∪ C) + pairPred D o A + pairPred D o B + pairPred D o C = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  simp only [pairPred_eq]
  simp only [cr_union_left hABC, cr_union_right hABC, cr_union_left hAB,
    cr_union_right hAB, cr_union_left hBC, cr_union_right hBC,
    cr_union_left hAC, cr_union_right hAC]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, hI⟩
  have hpos : 0 < |I3 w A B C o| := abs_pos.mpr hI
  refine ⟨|I3 w A B C o| / 7, div_pos hpos (by norm_num), fun D => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hq := quad_I3 D o hAB hBC hAC
  obtain ⟨a1, b1⟩ := abs_lt.mp (hcon (A ∪ B ∪ C) o)
  obtain ⟨a2, b2⟩ := abs_lt.mp (hcon (A ∪ B) o)
  obtain ⟨a3, b3⟩ := abs_lt.mp (hcon (B ∪ C) o)
  obtain ⟨a4, b4⟩ := abs_lt.mp (hcon (A ∪ C) o)
  obtain ⟨a5, b5⟩ := abs_lt.mp (hcon A o)
  obtain ⟨a6, b6⟩ := abs_lt.mp (hcon B o)
  obtain ⟨a7, b7⟩ := abs_lt.mp (hcon C o)
  have hI3 : I3 w A B C o = w.prob (A ∪ B ∪ C) o - w.prob (A ∪ B) o
      - w.prob (B ∪ C) o - w.prob (A ∪ C) o + w.prob A o + w.prob B o
      + w.prob C o := rfl
  rcases abs_cases (I3 w A B C o) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨ε, hε, h⟩
  obtain ⟨S, o, hS⟩ := h (fun _ _ _ => 0)
  simp [pairPred, w0] at hS
  linarith

def qD (w : World) (i j : Fin w.nPaths) (o : Fin w.nOut) : ℝ :=
  if i = j then w.prob {i} o else I2 w {i} {j} o / 2

lemma step (w : World)
    (h3 : ∀ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      Disjoint A B → Disjoint B C → Disjoint A C → I3 w A B C o = 0)
    (o : Fin w.nOut) (a : Fin w.nPaths) (T : Finset (Fin w.nPaths)) (ha : a ∉ T) :
    w.prob (insert a T) o = w.prob T o + w.prob {a} o + ∑ j ∈ T, I2 w {a} {j} o := by
  revert ha
  refine Finset.induction_on T ?_ ?_
  · intro _
    simp [w.blocked]
  · intro b U hbU ih ha
    have hab : a ≠ b := fun h => ha (by rw [h]; exact Finset.mem_insert_self b U)
    have haU : a ∉ U := fun h => ha (Finset.mem_insert_of_mem h)
    have hI := h3 {a} {b} U o (Finset.disjoint_singleton_left.mpr (by simp [hab]))
      (Finset.disjoint_singleton_left.mpr hbU) (Finset.disjoint_singleton_left.mpr haU)
    unfold I3 at hI
    have e1 : ({a} ∪ {b} ∪ U : Finset (Fin w.nPaths)) = insert a (insert b U) := by
      rw [Finset.insert_eq a, Finset.insert_eq b, Finset.union_assoc]
    have e2 : ({b} ∪ U : Finset (Fin w.nPaths)) = insert b U := (Finset.insert_eq b U).symm
    have e3 : ({a} ∪ U : Finset (Fin w.nPaths)) = insert a U := (Finset.insert_eq a U).symm
    rw [e1] at hI
    rw [e2] at hI
    rw [e3] at hI
    have hI2 : I2 w {a} {b} o = w.prob ({a} ∪ {b}) o - w.prob {a} o - w.prob {b} o := rfl
    rw [Finset.sum_insert hbU]
    linarith [ih haU, hI, hI2]

lemma full (w : World)
    (h3 : ∀ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      Disjoint A B → Disjoint B C → Disjoint A C → I3 w A B C o = 0)
    (o : Fin w.nOut) (S : Finset (Fin w.nPaths)) :
    w.prob S o = pairPred (qD w) o S := by
  refine Finset.induction_on S ?_ ?_
  · simp [pairPred, w.blocked]
  · intro a T haT ih
    rw [step w h3 o a T haT, ih]
    unfold pairPred
    simp only [Finset.sum_insert haT, Finset.sum_add_distrib]
    have hDaa : qD w a a o = w.prob {a} o := by rw [qD, if_pos rfl]
    have hDa : ∀ j ∈ T, qD w a j o = I2 w {a} {j} o / 2 := by
      intro j hj
      have hne : a ≠ j := fun h => haT (by rw [h]; exact hj)
      rw [qD, if_neg hne]
    have hDa' : ∀ i ∈ T, qD w i a o = I2 w {a} {i} o / 2 := by
      intro i hi
      have hne : i ≠ a := fun h => haT (by rw [← h]; exact hi)
      rw [qD, if_neg hne]
      unfold I2
      rw [Finset.union_comm {i} {a}]
      ring
    have s1 : ∑ j ∈ T, qD w a j o = (∑ j ∈ T, I2 w {a} {j} o) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl hDa
    have s2 : ∑ i ∈ T, qD w i a o = (∑ j ∈ T, I2 w {a} {j} o) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl hDa'
    linarith [hDaa, s1, s2]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨ε, hε, h⟩
  by_contra hH
  have h3 : ∀ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      Disjoint A B → Disjoint B C → Disjoint A C → I3 w A B C o = 0 := by
    intro A B C o h1 h2 h4
    by_contra hne
    exact hH ⟨A, B, C, o, h1, h2, h4, hne⟩
  obtain ⟨S, o, hS⟩ := h (qD w)
  rw [full w h3 o S, sub_self, abs_zero] at hS
  linarith
