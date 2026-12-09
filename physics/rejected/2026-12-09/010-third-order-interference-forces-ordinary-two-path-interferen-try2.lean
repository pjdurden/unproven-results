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
/-- Ordinary (second-order) interference between two nonempty disjoint sets of slits
at some detector pixel. -/
def PairInterference (w : World) : Prop :=
  ∃ (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ I2 w A B o ≠ 0

def Result (w : World) : Prop := 3 ≤ w.nPaths ∧ PairInterference w

-- @@ Proof
lemma I3_empty_left (w : World) (B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w ∅ B C o = 0 := by
  unfold I3
  simp only [Finset.empty_union, w.blocked]
  ring

lemma I3_empty_mid (w : World) (A C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A ∅ C o = 0 := by
  unfold I3
  simp only [Finset.union_empty, Finset.empty_union, w.blocked]
  ring

lemma I3_empty_right (w : World) (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A B ∅ o = 0 := by
  unfold I3
  simp only [Finset.union_empty, Finset.empty_union, w.blocked]
  ring

lemma I3_decomp (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A B C o = I2 w (A ∪ B) C o - I2 w A C o - I2 w B C o := by
  unfold I3 I2
  ring

lemma three_le (w : World) {A B C : Finset (Fin w.nPaths)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 3 ≤ w.nPaths := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  have hab : a ≠ b := fun e => Finset.disjoint_left.mp hAB ha (by rw [e]; exact hb)
  have hac : a ≠ c := fun e => Finset.disjoint_left.mp hAC ha (by rw [e]; exact hc)
  have hbc : b ≠ c := fun e => Finset.disjoint_left.mp hBC hb (by rw [e]; exact hc)
  have h3 : ({a, b, c} : Finset (Fin w.nPaths)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hle := Finset.card_le_univ ({a, b, c} : Finset (Fin w.nPaths))
  rw [h3, Fintype.card_fin] at hle
  exact hle

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨A, B, C, o, hAB, hBC, hAC, h⟩ := hw
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h (I3_empty_left w B C o)
  have hB : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h (I3_empty_mid w A C o)
  have hC : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h (I3_empty_right w A B o)
  refine ⟨three_le w hAB hBC hAC hA hB hC, ?_⟩
  by_cases h1 : I2 w (A ∪ B) C o = 0
  · by_cases h2 : I2 w A C o = 0
    · refine ⟨B, C, o, hBC, hB, hC, ?_⟩
      intro h3
      apply h
      rw [I3_decomp, h1, h2, h3]
      ring
    · exact ⟨A, C, o, hAC, hA, hC, h2⟩
  · obtain ⟨a, ha⟩ := hA
    exact ⟨A ∪ B, C, o, Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩,
      ⟨a, Finset.mem_union_left _ ha⟩, hC, h1⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨-, A, B, o, -, -, -, h⟩
  apply h
  simp [I2, w0]
