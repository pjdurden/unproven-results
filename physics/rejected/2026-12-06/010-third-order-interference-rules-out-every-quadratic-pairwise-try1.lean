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
/-- The statistics have a quadratic ("pairwise interference", decoherence-functional)
model: a real kernel on pairs of individual paths, for each outcome, whose sum over
the open paths gives every detection probability. Every Born-rule model, with pure
or mixed states and real, complex or quaternionic amplitudes, is of this form. -/
def QuadraticModel (w : World) : Prop :=
  ∃ K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ,
    ∀ S o, w.prob S o = ∑ i ∈ S, ∑ j ∈ S, K o i j

def Result (w : World) : Prop := ¬ QuadraticModel w

-- @@ Proof
def Bil {n : ℕ} (K : Fin n → Fin n → ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, K i j

lemma bil_union_left {n : ℕ} (K : Fin n → Fin n → ℝ) {S T : Finset (Fin n)}
    (U : Finset (Fin n)) (h : Disjoint S T) :
    Bil K (S ∪ T) U = Bil K S U + Bil K T U := by
  unfold Bil
  exact Finset.sum_union h

lemma bil_union_right {n : ℕ} (K : Fin n → Fin n → ℝ) (U : Finset (Fin n))
    {S T : Finset (Fin n)} (h : Disjoint S T) :
    Bil K U (S ∪ T) = Bil K U S + Bil K U T := by
  unfold Bil
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_union h)

lemma quad_I3_zero (w : World) (K : Fin w.nOut → Fin w.nPaths → Fin w.nPaths → ℝ)
    (hK : ∀ S o, w.prob S o = ∑ i ∈ S, ∑ j ∈ S, K o i j)
    (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut)
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    I3 w A B C o = 0 := by
  have hq : ∀ S, w.prob S o = Bil (K o) S S := fun S => hK S o
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have e1 : Bil (K o) (A ∪ B ∪ C) (A ∪ B ∪ C) =
      Bil (K o) A A + Bil (K o) A B + Bil (K o) A C + Bil (K o) B A + Bil (K o) B B
      + Bil (K o) B C + Bil (K o) C A + Bil (K o) C B + Bil (K o) C C := by
    rw [bil_union_left _ _ hABC, bil_union_left _ _ hAB,
      bil_union_right _ _ hABC, bil_union_right _ _ hABC, bil_union_right _ _ hABC,
      bil_union_right _ _ hAB, bil_union_right _ _ hAB, bil_union_right _ _ hAB] <;> ring
  have e2 : Bil (K o) (A ∪ B) (A ∪ B) =
      Bil (K o) A A + Bil (K o) A B + Bil (K o) B A + Bil (K o) B B := by
    rw [bil_union_left _ _ hAB, bil_union_right _ _ hAB, bil_union_right _ _ hAB] <;> ring
  have e3 : Bil (K o) (B ∪ C) (B ∪ C) =
      Bil (K o) B B + Bil (K o) B C + Bil (K o) C B + Bil (K o) C C := by
    rw [bil_union_left _ _ hBC, bil_union_right _ _ hBC, bil_union_right _ _ hBC] <;> ring
  have e4 : Bil (K o) (A ∪ C) (A ∪ C) =
      Bil (K o) A A + Bil (K o) A C + Bil (K o) C A + Bil (K o) C C := by
    rw [bil_union_left _ _ hAC, bil_union_right _ _ hAC, bil_union_right _ _ hAC] <;> ring
  unfold I3
  simp only [hq]
  rw [e1, e2, e3, e4]
  ring

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Hypothesis at hw
  obtain ⟨A, B, C, o, hAB, hBC, hAC, h⟩ := hw
  unfold Result QuadraticModel
  rintro ⟨K, hK⟩
  exact h (quad_I3_zero w K hK A B C o hAB hBC hAC)

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  unfold Result QuadraticModel
  intro h
  apply h
  exact ⟨fun _ _ _ => 0, fun S o => by simp [w0]⟩

def Kof (w : World) (o : Fin w.nOut) (i j : Fin w.nPaths) : ℝ :=
  if i = j then w.prob {i} o else I2 w {i} {j} o / 2

lemma insert_step (w : World) (h : ¬ Hypothesis w) (o : Fin w.nOut) (a : Fin w.nPaths) :
    ∀ S : Finset (Fin w.nPaths), a ∉ S →
      w.prob (insert a S) o = w.prob S o + w.prob {a} o + ∑ j ∈ S, I2 w {a} {j} o := by
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp [w.blocked]
  · intro b S hb ih ha
    have hab : a ≠ b := fun e => ha (e ▸ Finset.mem_insert_self a S)
    have haS : a ∉ S := fun m => ha (Finset.mem_insert_of_mem m)
    have h3 : I3 w {a} S {b} o = 0 := by
      by_contra hne
      exact h ⟨{a}, S, {b}, o, Finset.disjoint_singleton_left.mpr haS,
        Finset.disjoint_singleton_right.mpr hb,
        Finset.disjoint_singleton.mpr hab, hne⟩
    unfold I3 at h3
    have e1 : ({a} ∪ S ∪ {b} : Finset (Fin w.nPaths)) = insert a (insert b S) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have e2 : ({a} ∪ S : Finset (Fin w.nPaths)) = insert a S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have e3 : (S ∪ {b} : Finset (Fin w.nPaths)) = insert b S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [e1, e2, e3] at h3
    rw [Finset.sum_insert hb]
    have hI : I2 w {a} {b} o = w.prob ({a} ∪ {b}) o - w.prob {a} o - w.prob {b} o := rfl
    linarith [ih haS, hI, h3]

lemma quad_of_not (w : World) (h : ¬ Hypothesis w) (o : Fin w.nOut) :
    ∀ S : Finset (Fin w.nPaths), w.prob S o = ∑ i ∈ S, ∑ j ∈ S, Kof w o i j := by
  intro S
  refine Finset.induction_on S ?_ ?_
  · simp [w.blocked]
  · intro a S ha ih
    rw [insert_step w h o a S ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hrow : ∀ i ∈ S, ∑ j ∈ insert a S, Kof w o i j
        = Kof w o i a + ∑ j ∈ S, Kof w o i j :=
      fun i _ => Finset.sum_insert ha
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← ih]
    have hpair : ∀ j ∈ S, Kof w o a j + Kof w o j a = I2 w {a} {j} o := by
      intro j hj
      have hne : a ≠ j := fun e => ha (e ▸ hj)
      have hne' : j ≠ a := fun e => hne e.symm
      have hc : ({j} ∪ {a} : Finset (Fin w.nPaths)) = {a} ∪ {j} := Finset.union_comm _ _
      simp only [Kof, I2, if_neg hne, if_neg hne', hc]
      ring
    have hsum : ∑ j ∈ S, I2 w {a} {j} o
        = ∑ j ∈ S, Kof w o a j + ∑ j ∈ S, Kof w o j a := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl hpair).symm
    have hkaa : Kof w o a a = w.prob {a} o := by simp [Kof]
    linarith [hsum, hkaa]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  by_contra h
  unfold Result QuadraticModel at hR
  apply hR
  exact ⟨fun o i j => Kof w o i j, fun S o => quad_of_not w h o S⟩
