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
/-- The statistics stay a uniform distance `ε` from every squared-amplitude
(Born-rule) model, with amplitudes in any real inner product space. -/
def Result (w : World) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (ψ : Fin w.nPaths → Fin w.nOut → V),
      ∃ (S : Finset (Fin w.nPaths)) (o : Fin w.nOut),
        ε ≤ |w.prob S o - ‖∑ i ∈ S, ψ i o‖ ^ 2|

-- @@ Proof
lemma born_I3 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b c : V) :
    ‖a + b + c‖ ^ 2 - ‖a + b‖ ^ 2 - ‖b + c‖ ^ 2 - ‖a + c‖ ^ 2
      + ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 = 0 := by
  have h1 := norm_add_sq_real (a + b) c
  have h2 := norm_add_sq_real a b
  have h3 := norm_add_sq_real b c
  have h4 := norm_add_sq_real a c
  rw [inner_add_left] at h1
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, h⟩
  have hd : 0 < |I3 w A B C o| := abs_pos.mpr h
  refine ⟨|I3 w A B C o| / 8, by positivity, ?_⟩
  intro V _ _ ψ
  by_contra hcon
  push_neg at hcon
  have e3 : ∑ i ∈ A ∪ B ∪ C, ψ i o
      = ∑ i ∈ A, ψ i o + ∑ i ∈ B, ψ i o + ∑ i ∈ C, ψ i o := by
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.sum_union hAB]
  have e1 : ∑ i ∈ A ∪ B, ψ i o = ∑ i ∈ A, ψ i o + ∑ i ∈ B, ψ i o :=
    Finset.sum_union hAB
  have e2 : ∑ i ∈ B ∪ C, ψ i o = ∑ i ∈ B, ψ i o + ∑ i ∈ C, ψ i o :=
    Finset.sum_union hBC
  have e4 : ∑ i ∈ A ∪ C, ψ i o = ∑ i ∈ A, ψ i o + ∑ i ∈ C, ψ i o :=
    Finset.sum_union hAC
  have key : ‖∑ i ∈ A ∪ B ∪ C, ψ i o‖ ^ 2 - ‖∑ i ∈ A ∪ B, ψ i o‖ ^ 2
      - ‖∑ i ∈ B ∪ C, ψ i o‖ ^ 2 - ‖∑ i ∈ A ∪ C, ψ i o‖ ^ 2
      + ‖∑ i ∈ A, ψ i o‖ ^ 2 + ‖∑ i ∈ B, ψ i o‖ ^ 2 + ‖∑ i ∈ C, ψ i o‖ ^ 2 = 0 := by
    rw [e3, e1, e2, e4]
    exact born_I3 _ _ _
  have hI : I3 w A B C o = w.prob (A ∪ B ∪ C) o - w.prob (A ∪ B) o - w.prob (B ∪ C) o
      - w.prob (A ∪ C) o + w.prob A o + w.prob B o + w.prob C o := rfl
  obtain ⟨a1, b1⟩ := abs_lt.mp (hcon (A ∪ B ∪ C) o)
  obtain ⟨a2, b2⟩ := abs_lt.mp (hcon (A ∪ B) o)
  obtain ⟨a3, b3⟩ := abs_lt.mp (hcon (B ∪ C) o)
  obtain ⟨a4, b4⟩ := abs_lt.mp (hcon (A ∪ C) o)
  obtain ⟨a5, b5⟩ := abs_lt.mp (hcon A o)
  obtain ⟨a6, b6⟩ := abs_lt.mp (hcon B o)
  obtain ⟨a7, b7⟩ := abs_lt.mp (hcon C o)
  rcases abs_cases (I3 w A B C o) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨ε, hε, h⟩
  obtain ⟨S, o, hS⟩ := h ℝ (fun _ _ => (0 : ℝ))
  change ε ≤ |(0 : ℝ) - ‖∑ i ∈ S, (0 : ℝ)‖ ^ 2| at hS
  rw [Finset.sum_const_zero] at hS
  norm_num at hS <;> linarith
