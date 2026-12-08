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
/-- Cross term of a two-index path kernel between path sets `S` and `T`. -/
def cross {n : ℕ} (K : Fin n → Fin n → ℂ) (S T : Finset (Fin n)) : ℂ :=
  ∑ i ∈ S, ∑ j ∈ T, K i j

/-- `D` is a quantum (decoherence-kernel) model of the world: every detection
probability is the real part of the kernel summed over pairs of open paths.
This covers the Born rule with pure or mixed states, arbitrary detector effects
and any Hilbert space. -/
def QuantumModel (w : World) (D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℂ) : Prop :=
  ∀ S o, w.prob S o = (cross (D o) S S).re

/-- No two-path kernel model, quantum or otherwise, reproduces the statistics. -/
def Result (w : World) : Prop :=
  ¬ ∃ D : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℂ, QuantumModel w D

-- @@ Proof
lemma cross_union_left {n : ℕ} (K : Fin n → Fin n → ℂ) {S T : Finset (Fin n)}
    (h : Disjoint S T) : ∀ U, cross K (S ∪ T) U = cross K S U + cross K T U := by
  intro U
  unfold cross
  rw [Finset.sum_union h]

lemma cross_union_right {n : ℕ} (K : Fin n → Fin n → ℂ) {S T : Finset (Fin n)}
    (h : Disjoint S T) : ∀ U, cross K U (S ∪ T) = cross K U S + cross K U T := by
  intro U
  unfold cross
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_union h]

lemma cross_I3 {n : ℕ} (K : Fin n → Fin n → ℂ) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    cross K (A ∪ B ∪ C) (A ∪ B ∪ C) - cross K (A ∪ B) (A ∪ B) - cross K (B ∪ C) (B ∪ C)
      - cross K (A ∪ C) (A ∪ C) + cross K A A + cross K B B + cross K C C = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  simp only [cross_union_left K hABC, cross_union_left K hAB, cross_union_left K hBC,
    cross_union_left K hAC, cross_union_right K hABC, cross_union_right K hAB,
    cross_union_right K hBC, cross_union_right K hAC]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, hI⟩ ⟨D, hD⟩
  unfold QuantumModel at hD
  apply hI
  have h := congrArg Complex.re (cross_I3 (D o) hAB hBC hAC)
  simp only [Complex.add_re, Complex.sub_re, Complex.zero_re] at h
  unfold I3
  simp only [hD]
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  intro h
  apply h
  refine ⟨fun _ _ _ => 0, ?_⟩
  intro S o
  simp [cross, w0]

lemma I3_eq_zero_of_not (w : World) (hn : ¬ Hypothesis w) {A B C : Finset (Fin w.nPaths)}
    (o : Fin w.nOut) (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    I3 w A B C o = 0 := by
  by_contra h
  exact hn ⟨A, B, C, o, hAB, hBC, hAC, h⟩

lemma I2_comm (w : World) (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I2 w A B o = I2 w B A o := by
  unfold I2
  rw [Finset.union_comm]
  ring

lemma I2_empty (w : World) (A : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    I2 w A ∅ o = 0 := by
  unfold I2
  rw [Finset.union_empty, w.blocked o]
  ring

lemma I2_union_right (w : World) (hn : ¬ Hypothesis w) {Z X Y : Finset (Fin w.nPaths)}
    (o : Fin w.nOut) (hXY : Disjoint X Y) (hZX : Disjoint Z X) (hZY : Disjoint Z Y) :
    I2 w Z (X ∪ Y) o = I2 w Z X o + I2 w Z Y o := by
  have h := I3_eq_zero_of_not w hn o hZX hXY hZY
  unfold I3 at h
  unfold I2
  rw [← Finset.union_assoc]
  linarith

lemma I2_singleton_sum (w : World) (hn : ¬ Hypothesis w) (o : Fin w.nOut)
    (a : Fin w.nPaths) :
    ∀ T : Finset (Fin w.nPaths), a ∉ T → I2 w {a} T o = ∑ j ∈ T, I2 w {a} {j} o := by
  intro T
  refine Finset.induction_on T ?_ ?_
  · intro _
    rw [I2_empty, Finset.sum_empty]
  · intro b T hb ih ha
    have hab : a ≠ b := by
      intro h
      apply ha
      subst h
      exact Finset.mem_insert_self _ _
    have haT : a ∉ T := fun h => ha (Finset.mem_insert_of_mem h)
    rw [Finset.sum_insert hb, Finset.insert_eq,
      I2_union_right w hn o (Finset.disjoint_singleton_left.mpr hb)
        (Finset.disjoint_singleton.mpr hab) (Finset.disjoint_singleton_left.mpr haT),
      ih haT]

/-- The reconstructed real kernel of a world without third-order interference. -/
def kerR (w : World) (o : Fin w.nOut) (i j : Fin w.nPaths) : ℝ :=
  if i = j then w.prob {i} o else I2 w {i} {j} o / 2

lemma kerR_pair (w : World) (o : Fin w.nOut) {a j : Fin w.nPaths} (h : a ≠ j) :
    kerR w o a j + kerR w o j a = I2 w {a} {j} o := by
  unfold kerR
  rw [if_neg h, if_neg (Ne.symm h), I2_comm w {j} {a} o]
  ring

lemma prob_eq_kernel (w : World) (hn : ¬ Hypothesis w) (o : Fin w.nOut) :
    ∀ S : Finset (Fin w.nPaths), w.prob S o = ∑ i ∈ S, ∑ j ∈ S, kerR w o i j := by
  intro S
  refine Finset.induction_on S ?_ ?_
  · rw [Finset.sum_empty, w.blocked o]
  · intro a T ha ih
    have hcross : ∑ j ∈ T, (kerR w o a j + kerR w o j a) = I2 w {a} T o := by
      rw [I2_singleton_sum w hn o a T ha]
      apply Finset.sum_congr rfl
      intro j hj
      exact kerR_pair w o (fun h => ha (by rw [h]; exact hj))
    have hI : w.prob (insert a T) o = w.prob T o + w.prob {a} o + I2 w {a} T o := by
      rw [Finset.insert_eq]
      unfold I2
      ring
    have hkaa : kerR w o a a = w.prob {a} o := by
      unfold kerR
      rw [if_pos rfl]
    rw [hI, ih, ← hcross]
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, hkaa]
    ring

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  by_contra hn
  apply hR
  refine ⟨fun o i j => ((kerR w o i j : ℝ) : ℂ), ?_⟩
  unfold QuantumModel
  intro S o
  rw [prob_eq_kernel w hn o S]
  simp only [cross, Complex.re_sum, Complex.ofReal_re]
