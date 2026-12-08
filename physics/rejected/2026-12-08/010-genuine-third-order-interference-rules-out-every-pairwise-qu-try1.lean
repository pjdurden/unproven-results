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
/-- The statistics of `w` cannot be produced by any pairwise-quadratic rule:
there is no real kernel `K o i j` (one per outcome, any sign, no symmetry or
positivity required) with `prob S o = ∑_{i ∈ S} ∑_{j ∈ S} K o i j`. Born-rule
probabilities `‖∑_{i∈S} ψ_i‖²`, for pure or mixed states in any Hilbert space,
all have this form. -/
def Result (w : World) : Prop :=
  ¬ ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
      ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
        w.prob S o = ∑ i ∈ S, ∑ j ∈ S, K o i j

-- @@ Proof
lemma pair_split {n : ℕ} (k : Fin n → Fin n → ℝ) (S T : Finset (Fin n))
    (h : Disjoint S T) :
    ∑ i ∈ S ∪ T, ∑ j ∈ S ∪ T, k i j
      = ∑ i ∈ S, ∑ j ∈ S, k i j + ∑ i ∈ T, ∑ j ∈ T, k i j
        + ∑ i ∈ S, ∑ j ∈ T, k i j + ∑ i ∈ T, ∑ j ∈ S, k i j := by
  simp only [Finset.sum_union h, Finset.sum_add_distrib] <;> ring

lemma cross_union {n : ℕ} (k : Fin n → Fin n → ℝ) (A B C : Finset (Fin n))
    (h : Disjoint A B) :
    ∑ i ∈ A ∪ B, ∑ j ∈ C, k i j
      = ∑ i ∈ A, ∑ j ∈ C, k i j + ∑ i ∈ B, ∑ j ∈ C, k i j :=
  Finset.sum_union h

lemma cross_union' {n : ℕ} (k : Fin n → Fin n → ℝ) (A B C : Finset (Fin n))
    (h : Disjoint A B) :
    ∑ i ∈ C, ∑ j ∈ A ∪ B, k i j
      = ∑ i ∈ C, ∑ j ∈ A, k i j + ∑ i ∈ C, ∑ j ∈ B, k i j := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_union h)

lemma I3_quadratic_zero {n : ℕ} (k : Fin n → Fin n → ℝ) (A B C : Finset (Fin n))
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    ∑ i ∈ A ∪ B ∪ C, ∑ j ∈ A ∪ B ∪ C, k i j
      - ∑ i ∈ A ∪ B, ∑ j ∈ A ∪ B, k i j
      - ∑ i ∈ B ∪ C, ∑ j ∈ B ∪ C, k i j
      - ∑ i ∈ A ∪ C, ∑ j ∈ A ∪ C, k i j
      + ∑ i ∈ A, ∑ j ∈ A, k i j + ∑ i ∈ B, ∑ j ∈ B, k i j
      + ∑ i ∈ C, ∑ j ∈ C, k i j = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  have e1 := pair_split k (A ∪ B) C hABC
  have e2 := pair_split k A B hAB
  have e3 := pair_split k B C hBC
  have e4 := pair_split k A C hAC
  have e5 := cross_union k A B C hAB
  have e6 := cross_union' k A B C hAB
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, hI⟩ ⟨K, hK⟩
  apply hI
  simp only [I3, hK]
  exact I3_quadratic_zero (K o) A B C hAB hBC hAC

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  intro h
  apply h
  refine ⟨fun _ _ _ => (0 : ℝ), ?_⟩
  intro S o
  simp [w0]
