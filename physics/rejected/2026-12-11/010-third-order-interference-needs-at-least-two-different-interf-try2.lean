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
/-- Two different unordered pairs of disjoint path sets both show ordinary
two-path interference at the same detector outcome. -/
def Result (w : World) : Prop :=
  ∃ (X Y X' Y' : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    Disjoint X Y ∧ Disjoint X' Y' ∧
    ¬ (X = X' ∧ Y = Y') ∧ ¬ (X = Y' ∧ Y = X') ∧
    I2 w X Y o ≠ 0 ∧ I2 w X' Y' o ≠ 0

-- @@ Proof
lemma I3_empty_left (w : World) (B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w ∅ B C o = 0 := by
  unfold I3
  simp only [Finset.empty_union, w.blocked] <;> ring

lemma I3_empty_mid (w : World) (A C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A ∅ C o = 0 := by
  unfold I3
  simp only [Finset.empty_union, Finset.union_empty, w.blocked] <;> ring

lemma e1 (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A B C o = I2 w (A ∪ B) C o - I2 w A C o - I2 w B C o := by
  unfold I3 I2
  ring

lemma e2 (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A B C o = I2 w (A ∪ C) B o - I2 w A B o - I2 w B C o := by
  unfold I3 I2
  rw [Finset.union_right_comm A C B]
  ring

lemma e3 (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A B C o = I2 w A (B ∪ C) o - I2 w A B o - I2 w A C o := by
  unfold I3 I2
  rw [← Finset.union_assoc A B C]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, h⟩
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h (I3_empty_left w B C o)
  have hB : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h (I3_empty_mid w A C o)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have naB : a ∉ B := Finset.disjoint_left.mp hAB ha
  have naC : a ∉ C := Finset.disjoint_left.mp hAC ha
  have nbC : b ∉ C := Finset.disjoint_left.mp hBC hb
  have hAneB : A ≠ B := fun e => naB (by rw [← e]; exact ha)
  have hAneC : A ≠ C := fun e => naC (by rw [← e]; exact ha)
  have hBneC : B ≠ C := fun e => nbC (by rw [← e]; exact hb)
  have hABneB : A ∪ B ≠ B := fun e =>
    naB (by rw [← e]; exact Finset.mem_union.mpr (Or.inl ha))
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hACB : Disjoint (A ∪ C) B := Finset.disjoint_union_left.mpr ⟨hAB, hBC.symm⟩
  have hA_BC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  have E1 := e1 w A B C o
  have E2 := e2 w A B C o
  have E3 := e3 w A B C o
  by_cases pAB : I2 w A B o = 0
  · by_cases pAC : I2 w A C o = 0
    · by_cases pBC : I2 w B C o = 0
      · have n1 : I2 w (A ∪ B) C o ≠ 0 := fun hz => h (by linarith)
        have n2 : I2 w (A ∪ C) B o ≠ 0 := fun hz => h (by linarith)
        exact ⟨A ∪ B, C, A ∪ C, B, o, hABC, hACB,
          (fun hh => hBneC hh.2.symm), (fun hh => hABneB hh.1), n1, n2⟩
      · have n1 : I2 w A (B ∪ C) o ≠ 0 := fun hz => h (by linarith)
        exact ⟨A, B ∪ C, B, C, o, hA_BC, hBC,
          (fun hh => hAneB hh.1), (fun hh => hAneC hh.1), n1, pBC⟩
    · by_cases pBC : I2 w B C o = 0
      · have n1 : I2 w (A ∪ C) B o ≠ 0 := fun hz => h (by linarith)
        exact ⟨A ∪ C, B, A, C, o, hACB, hAC,
          (fun hh => hBneC hh.2), (fun hh => hAneB hh.2.symm), n1, pAC⟩
      · exact ⟨A, C, B, C, o, hAC, hBC,
          (fun hh => hAneB hh.1), (fun hh => hAneC hh.1), pAC, pBC⟩
  · by_cases pAC : I2 w A C o = 0
    · by_cases pBC : I2 w B C o = 0
      · have n1 : I2 w (A ∪ B) C o ≠ 0 := fun hz => h (by linarith)
        exact ⟨A ∪ B, C, A, B, o, hABC, hAB,
          (fun hh => hBneC hh.2.symm), (fun hh => hABneB hh.1), n1, pAB⟩
      · exact ⟨A, B, B, C, o, hAB, hBC,
          (fun hh => hAneB hh.1), (fun hh => hAneC hh.1), pAB, pBC⟩
    · exact ⟨A, B, A, C, o, hAB, hAC,
        (fun hh => hBneC hh.2), (fun hh => hAneC hh.1), pAB, pAC⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨X, Y, X', Y', o, -, -, -, -, h, -⟩
  apply h
  simp [I2, w0]
