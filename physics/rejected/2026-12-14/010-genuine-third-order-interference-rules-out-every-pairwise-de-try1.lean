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
/-- The bilinear pairing of path sets `X`, `Y` induced by a kernel `K` on pairs of paths. -/
def pairForm (n : ℕ) (K : Fin n → Fin n → ℝ) (X Y : Finset (Fin n)) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, K i j

/-- No pairwise kernel (decoherence functional, density matrix, or Born-rule amplitude
product) reproduces the detection statistics as a quadratic measure. -/
def Result (w : World) : Prop :=
  ¬ ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
      w.prob S o = pairForm w.nPaths (K o) S S

-- @@ Proof
lemma pf_union_left {n : ℕ} (K : Fin n → Fin n → ℝ) {X Y : Finset (Fin n)}
    (h : Disjoint X Y) (Z : Finset (Fin n)) :
    pairForm n K (X ∪ Y) Z = pairForm n K X Z + pairForm n K Y Z := by
  unfold pairForm
  exact Finset.sum_union h

lemma pf_union_right {n : ℕ} (K : Fin n → Fin n → ℝ) {X Y : Finset (Fin n)}
    (h : Disjoint X Y) (Z : Finset (Fin n)) :
    pairForm n K Z (X ∪ Y) = pairForm n K Z X + pairForm n K Z Y := by
  unfold pairForm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_union h)

lemma pf_I3 {n : ℕ} (K : Fin n → Fin n → ℝ) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    pairForm n K (A ∪ B ∪ C) (A ∪ B ∪ C) - pairForm n K (A ∪ B) (A ∪ B)
      - pairForm n K (B ∪ C) (B ∪ C) - pairForm n K (A ∪ C) (A ∪ C)
      + pairForm n K A A + pairForm n K B B + pairForm n K C C = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  simp only [pf_union_left K hABC, pf_union_right K hABC,
    pf_union_left K hAB, pf_union_right K hAB,
    pf_union_left K hBC, pf_union_right K hBC,
    pf_union_left K hAC, pf_union_right K hAC]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨A, B, C, o, hAB, hBC, hAC, h⟩ := hw
  unfold Result
  rintro ⟨K, hK⟩
  apply h
  unfold I3
  rw [hK (A ∪ B ∪ C) o, hK (A ∪ B) o, hK (B ∪ C) o, hK (A ∪ C) o,
    hK A o, hK B o, hK C o]
  exact pf_I3 (K o) hAB hBC hAC

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  unfold Result
  intro h
  apply h
  refine ⟨fun _ _ _ => 0, ?_⟩
  intro S o
  simp [pairForm, w0]
