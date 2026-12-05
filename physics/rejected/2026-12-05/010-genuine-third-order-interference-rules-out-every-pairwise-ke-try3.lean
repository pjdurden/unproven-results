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
/-- Probability rule given by a two-path kernel `D`: the rate for open set `S` at outcome
`o` is the double sum of `D i j o` over ordered pairs of open paths. Born rule, density
matrices, decoherence functionals and classical path mixtures all have this form. -/
def kernelProb {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (S : Finset (Fin n)) (o : Fin m) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, D i j o

/-- No two-path kernel, of any kind, reproduces the detection statistics of the world. -/
def Result (w : World) : Prop :=
  ¬ ∃ D : Fin w.nPaths → Fin w.nPaths → Fin w.nOut → ℝ,
      ∀ S o, w.prob S o = kernelProb D S o

-- @@ Proof
/-- Cross sum of a kernel over two sets of paths. -/
def pairSum {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (X Y : Finset (Fin n)) (o : Fin m) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, D i j o

lemma kernelProb_eq {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (S : Finset (Fin n)) (o : Fin m) :
    kernelProb D S o = pairSum D S S o := rfl

lemma pairSum_union_left {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) {X Y : Finset (Fin n)}
    (h : Disjoint X Y) (Z : Finset (Fin n)) (o : Fin m) :
    pairSum D (X ∪ Y) Z o = pairSum D X Z o + pairSum D Y Z o := by
  unfold pairSum
  exact Finset.sum_union h

lemma pairSum_union_right {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) {X Y : Finset (Fin n)}
    (h : Disjoint X Y) (Z : Finset (Fin n)) (o : Fin m) :
    pairSum D Z (X ∪ Y) o = pairSum D Z X o + pairSum D Z Y o := by
  unfold pairSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_union h

/-- Any two-path kernel rule has vanishing third-order interference on disjoint sets. -/
lemma kernel_I3 {n m : ℕ} (D : Fin n → Fin n → Fin m → ℝ) (A B C : Finset (Fin n)) (o : Fin m)
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    kernelProb D (A ∪ B ∪ C) o - kernelProb D (A ∪ B) o - kernelProb D (B ∪ C) o
      - kernelProb D (A ∪ C) o + kernelProb D A o + kernelProb D B o + kernelProb D C o = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  simp only [kernelProb_eq]
  simp only [pairSum_union_left D hABC, pairSum_union_left D hAB, pairSum_union_left D hBC,
    pairSum_union_left D hAC]
  simp only [pairSum_union_right D hABC, pairSum_union_right D hAB, pairSum_union_right D hBC,
    pairSum_union_right D hAC]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw hk
  obtain ⟨A, B, C, o, hAB, hBC, hAC, h⟩ := hw
  obtain ⟨D, hD⟩ := hk
  apply h
  unfold I3
  simp only [hD]
  exact kernel_I3 D A B C o hAB hBC hAC

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, fun h => h ⟨fun _ _ _ => 0, ?_⟩⟩
  intro S o
  simp [kernelProb, w0]
