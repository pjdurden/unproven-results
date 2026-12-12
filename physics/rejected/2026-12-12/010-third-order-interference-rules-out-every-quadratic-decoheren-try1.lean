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
/-- The quadratic ("grade-2") measure built from a pair kernel `K`. -/
def quadMeasure (n : ℕ) (K : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, K i j

/-- The statistics come from some pair kernel per outcome: Born rule for pure or
mixed states, decoherence functionals, classical statistics, ... -/
def QuadraticModel (w : World) : Prop :=
  ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ S o, w.prob S o = quadMeasure w.nPaths (K o) S

def Result (w : World) : Prop :=
  3 ≤ w.nPaths ∧ ¬ QuadraticModel w

-- @@ Proof
lemma s_left {n : ℕ} (K : Fin n → Fin n → ℝ) {X Y : Finset (Fin n)}
    (Z : Finset (Fin n)) (h : Disjoint X Y) :
    ∑ i ∈ X ∪ Y, ∑ j ∈ Z, K i j
      = ∑ i ∈ X, ∑ j ∈ Z, K i j + ∑ i ∈ Y, ∑ j ∈ Z, K i j :=
  Finset.sum_union h

lemma s_right {n : ℕ} (K : Fin n → Fin n → ℝ) {X Y : Finset (Fin n)}
    (Z : Finset (Fin n)) (h : Disjoint X Y) :
    ∑ i ∈ Z, ∑ j ∈ X ∪ Y, K i j
      = ∑ i ∈ Z, ∑ j ∈ X, K i j + ∑ i ∈ Z, ∑ j ∈ Y, K i j := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_union h)

lemma q_union {n : ℕ} (K : Fin n → Fin n → ℝ) {X Y : Finset (Fin n)}
    (h : Disjoint X Y) :
    quadMeasure n K (X ∪ Y) = quadMeasure n K X + quadMeasure n K Y
      + ∑ i ∈ X, ∑ j ∈ Y, K i j + ∑ i ∈ Y, ∑ j ∈ X, K i j := by
  unfold quadMeasure
  rw [s_left K _ h, s_right K X h, s_right K Y h]
  ring

lemma q_I3 {n : ℕ} (K : Fin n → Fin n → ℝ) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    quadMeasure n K (A ∪ B ∪ C) - quadMeasure n K (A ∪ B) - quadMeasure n K (B ∪ C)
      - quadMeasure n K (A ∪ C) + quadMeasure n K A + quadMeasure n K B
      + quadMeasure n K C = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  rw [q_union K hABC, q_union K hAB, q_union K hBC, q_union K hAC,
    s_left K C hAB, s_right K C hAB]
  ring

lemma I3_empty_left (w : World) (B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w ∅ B C o = 0 := by
  simp only [I3, Finset.empty_union, Finset.union_empty, w.blocked]
  ring

lemma I3_empty_mid (w : World) (A C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A ∅ C o = 0 := by
  simp only [I3, Finset.empty_union, Finset.union_empty, w.blocked]
  ring

lemma I3_empty_right (w : World) (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A B ∅ o = 0 := by
  simp only [I3, Finset.empty_union, Finset.union_empty, w.blocked]
  ring

lemma card_disj {α : Type*} [DecidableEq α] {s t : Finset α} (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card := by
  have := Finset.card_union_add_card_inter s t
  rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty] at this
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, h⟩
  refine ⟨?_, ?_⟩
  · have hA : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact h (I3_empty_left w B C o))
    have hB : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact h (I3_empty_mid w A C o))
    have hC : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact h (I3_empty_right w A B o))
    have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
    have c1 := card_disj hAB
    have c2 := card_disj hABC
    have hle : (A ∪ B ∪ C).card ≤ w.nPaths := by
      simpa using Finset.card_le_univ (A ∪ B ∪ C)
    have p1 := hA.card_pos
    have p2 := hB.card_pos
    have p3' := hC.card_pos
    omega
  · rintro ⟨K, hK⟩
    apply h
    unfold I3
    simp only [hK]
    exact q_I3 (K o) hAB hBC hAC

theorem needs : ∃ w, ¬ Result w :=
  ⟨w0, fun hR => hR.2 ⟨fun _ _ _ => (0 : ℝ), fun S o => by simp [quadMeasure, w0]⟩⟩
