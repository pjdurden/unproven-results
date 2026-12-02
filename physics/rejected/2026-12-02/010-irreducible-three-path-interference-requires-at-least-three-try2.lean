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
/-- Irreducible three-path interference forces at least three distinct paths and
ordinary two-path interference: some two nonempty disjoint path sets `A`, `B` have
a nonzero second-order term at some detector pixel. -/
def Result (w : World) : Prop :=
  3 ≤ w.nPaths ∧ ∃ (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ I2 w A B o ≠ 0

-- @@ Proof
lemma I3_eq_I2 (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I3 w A B C o = I2 w (A ∪ B) C o - I2 w A C o - I2 w B C o := by
  unfold I3 I2
  ring

lemma I3_ne_A (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut)
    (h : I3 w A B C o ≠ 0) : A.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  apply h
  unfold I3
  simp only [Finset.empty_union, Finset.union_empty, w.blocked]
  ring

lemma I3_ne_B (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut)
    (h : I3 w A B C o ≠ 0) : B.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  apply h
  unfold I3
  simp only [Finset.empty_union, Finset.union_empty, w.blocked]
  ring

lemma I3_ne_C (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut)
    (h : I3 w A B C o ≠ 0) : C.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  apply h
  unfold I3
  simp only [Finset.empty_union, Finset.union_empty, w.blocked]
  ring

lemma three_le (w : World) (A B C : Finset (Fin w.nPaths))
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    3 ≤ w.nPaths := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  have hab : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp hAB ha hb
  have hbc : b ≠ c := by
    rintro rfl
    exact Finset.disjoint_left.mp hBC hb hc
  have hac : a ≠ c := by
    rintro rfl
    exact Finset.disjoint_left.mp hAC ha hc
  have h1 : a.val ≠ b.val := fun e => hab (Fin.ext e)
  have h2 : b.val ≠ c.val := fun e => hbc (Fin.ext e)
  have h3 : a.val ≠ c.val := fun e => hac (Fin.ext e)
  have la := a.isLt
  have lb := b.isLt
  have lc := c.isLt
  omega

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, h⟩
  have hA := I3_ne_A w A B C o h
  have hB := I3_ne_B w A B C o h
  have hC := I3_ne_C w A B C o h
  refine ⟨three_le w A B C hA hB hC hAB hBC hAC, ?_⟩
  by_cases h1 : I2 w (A ∪ B) C o = 0
  · by_cases h2 : I2 w A C o = 0
    · have h3 : I2 w B C o ≠ 0 := by
        intro h3
        apply h
        rw [I3_eq_I2, h1, h2, h3]
        ring
      exact ⟨B, C, o, hB, hC, hBC, h3⟩
    · exact ⟨A, C, o, hA, hC, hAC, h2⟩
  · exact ⟨A ∪ B, C, o, hA.mono Finset.subset_union_left, hC,
      Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩, h1⟩

/-- Classical additive statistics: detection probability proportional to the
number of open slits. -/
def pc (S : Finset (Fin 3)) (_ : Fin 1) : ℝ := (S.card : ℝ) / 3

def wClassical : World where
  nPaths := 3
  nOut := 1
  prob := pc
  nonneg := by
    intro S o
    unfold pc
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  blocked := by
    intro o
    unfold pc
    simp
  subnormalized := by
    intro S
    rw [Fin.sum_univ_one]
    unfold pc
    have h : S.card ≤ 3 := by simpa using S.card_le_univ
    rw [div_le_one (by norm_num : (0:ℝ) < 3)]
    exact_mod_cast h

lemma wClassical_I2 (A B : Finset (Fin wClassical.nPaths)) (o : Fin wClassical.nOut)
    (hd : Disjoint A B) : I2 wClassical A B o = 0 := by
  have h1 := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty, add_zero] at h1
  show ((A ∪ B).card : ℝ) / 3 - (A.card : ℝ) / 3 - (B.card : ℝ) / 3 = 0
  rw [h1]
  push_cast
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wClassical, ?_⟩
  rintro ⟨-, A, B, o, -, -, hd, h⟩
  exact h (wClassical_I2 A B o hd)
