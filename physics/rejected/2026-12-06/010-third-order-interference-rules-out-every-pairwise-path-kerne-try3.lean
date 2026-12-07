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
/-- A pairwise path-kernel model of a world: every detection probability is a sum
of contributions from ordered pairs of open paths. This covers the Born rule for
pure and mixed states (real part of a decoherence functional), classical
stochastic models (diagonal kernel), and any non-positive pairwise theory. -/
def PairModel (w : World) (D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ) : Prop :=
  ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    w.prob S o = ∑ i ∈ S, ∑ j ∈ S, D i j o

/-- No pairwise path kernel reproduces the world's detection statistics. -/
def Result (w : World) : Prop :=
  ¬ ∃ D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ, PairModel w D

-- @@ Proof
theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH
  unfold Hypothesis at hH
  obtain ⟨A, B, C, o, hAB, hBC, hAC, hne⟩ := hH
  unfold Result
  rintro ⟨D, hD⟩
  unfold PairModel at hD
  apply hne
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  unfold I3
  simp only [hD]
  simp only [Finset.sum_union hABC, Finset.sum_union hAB, Finset.sum_union hBC,
    Finset.sum_union hAC, Finset.sum_add_distrib]
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  unfold Result
  intro h
  apply h
  refine ⟨fun _ _ _ => 0, ?_⟩
  unfold PairModel
  intro S o
  simp [w0]

lemma I2_comm (w : World) (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I2 w A B o = I2 w B A o := by
  unfold I2
  rw [Finset.union_comm]
  ring

lemma I2_single_sum (w : World)
    (h0 : ∀ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      Disjoint A B → Disjoint B C → Disjoint A C → I3 w A B C o = 0)
    (a : Fin w.nPaths) (o : Fin w.nOut) (T : Finset (Fin w.nPaths)) :
    a ∉ T → I2 w {a} T o = ∑ j ∈ T, I2 w {a} {j} o := by
  refine Finset.induction_on T ?_ ?_
  · intro _
    simp [I2, w.blocked]
  · intro b T hb IH ha
    have hab : a ≠ b := fun e => ha (Finset.mem_insert.mpr (Or.inl e))
    have haT : a ∉ T := fun m => ha (Finset.mem_insert.mpr (Or.inr m))
    have h := h0 {a} {b} T o (Finset.disjoint_singleton.mpr hab)
      (Finset.disjoint_singleton_left.mpr hb) (Finset.disjoint_singleton_left.mpr haT)
    rw [Finset.sum_insert hb, ← IH haT]
    unfold I3 at h
    unfold I2
    rw [Finset.insert_eq, ← Finset.union_assoc]
    linarith

/-- The explicit kernel reconstructed from one- and two-slit data. -/
def kernel (w : World) (i j : Fin w.nPaths) (o : Fin w.nOut) : ℝ :=
  if i = j then w.prob {i} o else I2 w {i} {j} o / 2

lemma kernel_diag (w : World) (i : Fin w.nPaths) (o : Fin w.nOut) :
    kernel w i i o = w.prob {i} o := by
  unfold kernel
  rw [if_pos rfl]

lemma kernel_off (w : World) {i j : Fin w.nPaths} (o : Fin w.nOut) (h : i ≠ j) :
    kernel w i j o = I2 w {i} {j} o / 2 := by
  unfold kernel
  rw [if_neg h]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  unfold Result at hR
  by_contra hH
  unfold Hypothesis at hH
  have h0 : ∀ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      Disjoint A B → Disjoint B C → Disjoint A C → I3 w A B C o = 0 := by
    intro A B C o h1 h2 h3
    by_contra hne
    exact hH ⟨A, B, C, o, h1, h2, h3, hne⟩
  refine hR ⟨kernel w, ?_⟩
  unfold PairModel
  intro S o
  refine Finset.induction_on S ?_ ?_
  · simp [w.blocked]
  · intro a S ha IH
    have hS1 : ∑ j ∈ S, kernel w a j o = ∑ j ∈ S, I2 w {a} {j} o / 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : a ≠ j := fun e => ha (by rw [e]; exact hj)
      exact kernel_off w o hne
    have hS2 : ∑ i ∈ S, kernel w i a o = ∑ j ∈ S, I2 w {a} {j} o / 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ a := fun e => ha (by rw [← e]; exact hi)
      rw [kernel_off w o hne, I2_comm w {i} {a} o]
    have hsplit : w.prob (insert a S) o = w.prob {a} o + w.prob S o + I2 w {a} S o := by
      unfold I2
      rw [Finset.insert_eq]
      ring
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
    rw [← IH, kernel_diag, hS1, hS2, hsplit, I2_single_sum w h0 a o S ha,
      ← Finset.sum_div]
    ring
