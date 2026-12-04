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
/-- Born-rule prediction: each path `i` carries a vector amplitude `ψ i o` in `ℂ^d`
at pixel `o` (internal degrees of freedom allowed), and the click probability with
slits `S` open is the squared norm of the summed amplitude. -/
def bornProb {n m d : ℕ} (ψ : Fin n → Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin n)) (o : Fin m) : ℝ :=
  ‖∑ i ∈ S, ψ i o‖ ^ 2

/-- One fixed tolerance `ε > 0` separates the observed statistics from every quantum
(Born-rule) model of every internal dimension: each model misses some slit
configuration and pixel by at least `ε`. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (d : ℕ) (ψ : Fin w.nPaths → Fin w.nOut → EuclideanSpace ℂ (Fin d)),
      ∃ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
        ε ≤ |w.prob S o - bornProb ψ S o|

-- @@ Proof
lemma born_I3 {d : ℕ} (a b c : EuclideanSpace ℂ (Fin d)) :
    ‖a + b + c‖ ^ 2 - ‖a + b‖ ^ 2 - ‖b + c‖ ^ 2 - ‖a + c‖ ^ 2
      + ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 = 0 := by
  have h1 := norm_add_sq (𝕜 := ℂ) (a + b) c
  have h2 := norm_add_sq (𝕜 := ℂ) a b
  have h3 := norm_add_sq (𝕜 := ℂ) b c
  have h4 := norm_add_sq (𝕜 := ℂ) a c
  simp only [inner_add_left, map_add] at h1
  linarith

lemma sum_born_I3 {n m d : ℕ} (ψ : Fin n → Fin m → EuclideanSpace ℂ (Fin d))
    (A B C : Finset (Fin n)) (o : Fin m)
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    bornProb ψ (A ∪ B ∪ C) o - bornProb ψ (A ∪ B) o - bornProb ψ (B ∪ C) o
      - bornProb ψ (A ∪ C) o + bornProb ψ A o + bornProb ψ B o + bornProb ψ C o = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  simp only [bornProb, Finset.sum_union hABC, Finset.sum_union hAB,
    Finset.sum_union hBC, Finset.sum_union hAC]
  have := born_I3 (∑ i ∈ A, ψ i o) (∑ i ∈ B, ψ i o) (∑ i ∈ C, ψ i o)
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, hI⟩
  refine ⟨|I3 w A B C o| / 7, div_pos (abs_pos.mpr hI) (by norm_num), ?_⟩
  intro d ψ
  by_contra hcon
  push_neg at hcon
  have hq := sum_born_I3 ψ A B C o hAB hBC hAC
  have ht : I3 w A B C o = w.prob (A ∪ B ∪ C) o - w.prob (A ∪ B) o
      - w.prob (B ∪ C) o - w.prob (A ∪ C) o + w.prob A o + w.prob B o
      + w.prob C o := rfl
  have e1 := abs_lt.mp (hcon (A ∪ B ∪ C) o)
  have e2 := abs_lt.mp (hcon (A ∪ B) o)
  have e3 := abs_lt.mp (hcon (B ∪ C) o)
  have e4 := abs_lt.mp (hcon (A ∪ C) o)
  have e5 := abs_lt.mp (hcon A o)
  have e6 := abs_lt.mp (hcon B o)
  have e7 := abs_lt.mp (hcon C o)
  have hlt : |I3 w A B C o| < |I3 w A B C o| := by
    refine abs_lt.mpr ⟨?_, ?_⟩
    · linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2,
        e5.1, e5.2, e6.1, e6.2, e7.1, e7.2]
    · linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2,
        e5.1, e5.2, e6.1, e6.2, e7.1, e7.2]
  exact lt_irrefl _ hlt

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨ε, hε, h⟩
  obtain ⟨S, o, hS⟩ := h 0 (fun _ _ => 0)
  have h1 : w0.prob S o = 0 := rfl
  simp only [bornProb, Finset.sum_const_zero, norm_zero, h1] at hS
  norm_num at hS
  linarith
