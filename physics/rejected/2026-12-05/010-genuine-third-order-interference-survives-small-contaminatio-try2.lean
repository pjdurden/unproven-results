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
/-- Sorkin's third-order term for an arbitrary table of detection rates. -/
def I3of {n m : ℕ} (p : Finset (Fin n) → Fin m → ℝ) (A B C : Finset (Fin n)) (o : Fin m) : ℝ :=
  p (A ∪ B ∪ C) o - p (A ∪ B) o - p (B ∪ C) o - p (A ∪ C) o + p A o + p B o + p C o

/-- Rates seen when a fraction `t` of runs comes from another process `q` and every
rate is further shifted by a measurement error `r`. -/
def contaminated {n m : ℕ} (p q r : Finset (Fin n) → Fin m → ℝ) (t : ℝ) :
    Finset (Fin n) → Fin m → ℝ :=
  fun S o => (1 - t) * p S o + t * q S o + r S o

/-- Third-order interference is robust: some positive tolerance `δ` such that any
admixture (fraction below `δ`) of any process with rates in `[0,1]`, plus any
measurement error below `δ` on every rate, still leaves a nonzero third-order term. -/
def Result (w : World) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (q r : Finset (Fin w.nPaths) → Fin w.nOut → ℝ) (t : ℝ),
      (∀ S o, 0 ≤ q S o ∧ q S o ≤ 1) → (∀ S o, |r S o| < δ) → 0 ≤ t → t < δ →
      ∃ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
        Disjoint A B ∧ Disjoint B C ∧ Disjoint A C ∧
        I3of (contaminated w.prob q r t) A B C o ≠ 0

-- @@ Proof
lemma prob_le_one (w : World) (S : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    w.prob S o ≤ 1 := by
  calc w.prob S o ≤ ∑ o', w.prob S o' :=
        Finset.single_le_sum (fun i _ => w.nonneg S i) (Finset.mem_univ o)
    _ ≤ 1 := w.subnormalized S

lemma I3of_contaminated {n m : ℕ} (p q r : Finset (Fin n) → Fin m → ℝ) (t : ℝ)
    (A B C : Finset (Fin n)) (o : Fin m) :
    I3of (contaminated p q r t) A B C o
      = (1 - t) * I3of p A B C o + t * I3of q A B C o + I3of r A B C o := by
  simp only [I3of, contaminated]
  ring

lemma I3of_abs_le {n m : ℕ} (q : Finset (Fin n) → Fin m → ℝ)
    (hq : ∀ S o, 0 ≤ q S o ∧ q S o ≤ 1) (A B C : Finset (Fin n)) (o : Fin m) :
    |I3of q A B C o| ≤ 4 := by
  obtain ⟨a1, b1⟩ := hq (A ∪ B ∪ C) o
  obtain ⟨a2, b2⟩ := hq (A ∪ B) o
  obtain ⟨a3, b3⟩ := hq (B ∪ C) o
  obtain ⟨a4, b4⟩ := hq (A ∪ C) o
  obtain ⟨a5, b5⟩ := hq A o
  obtain ⟨a6, b6⟩ := hq B o
  obtain ⟨a7, b7⟩ := hq C o
  rw [abs_le]
  unfold I3of
  constructor <;> linarith

lemma I3of_abs_lt {n m : ℕ} (r : Finset (Fin n) → Fin m → ℝ) (δ : ℝ)
    (hr : ∀ S o, |r S o| < δ) (A B C : Finset (Fin n)) (o : Fin m) :
    |I3of r A B C o| < 7 * δ := by
  obtain ⟨a1, b1⟩ := abs_lt.mp (hr (A ∪ B ∪ C) o)
  obtain ⟨a2, b2⟩ := abs_lt.mp (hr (A ∪ B) o)
  obtain ⟨a3, b3⟩ := abs_lt.mp (hr (B ∪ C) o)
  obtain ⟨a4, b4⟩ := abs_lt.mp (hr (A ∪ C) o)
  obtain ⟨a5, b5⟩ := abs_lt.mp (hr A o)
  obtain ⟨a6, b6⟩ := abs_lt.mp (hr B o)
  obtain ⟨a7, b7⟩ := abs_lt.mp (hr C o)
  rw [abs_lt]
  unfold I3of
  constructor <;> linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, hI⟩
  have hI' : I3of w.prob A B C o ≠ 0 := hI
  have hcpos : 0 < |I3of w.prob A B C o| := abs_pos.mpr hI'
  have hcle : |I3of w.prob A B C o| ≤ 4 :=
    I3of_abs_le w.prob (fun S o => ⟨w.nonneg S o, prob_le_one w S o⟩) A B C o
  refine ⟨|I3of w.prob A B C o| / 42, div_pos hcpos (by norm_num), ?_⟩
  intro q r t hq hr ht0 htδ
  refine ⟨A, B, C, o, hAB, hBC, hAC, ?_⟩
  rw [I3of_contaminated]
  obtain ⟨hy1, hy2⟩ := abs_le.mp (I3of_abs_le q hq A B C o)
  obtain ⟨hz1, hz2⟩ := abs_lt.mp (I3of_abs_lt r _ hr A B C o)
  have hty1 := mul_le_mul_of_nonneg_left hy1 ht0
  have hty2 := mul_le_mul_of_nonneg_left hy2 ht0
  intro h0
  have h0' : I3of w.prob A B C o - t * I3of w.prob A B C o + t * I3of q A B C o
      + I3of r A B C o = 0 := by linear_combination h0
  by_cases hx : 0 ≤ I3of w.prob A B C o
  · rw [abs_of_nonneg hx] at hcpos hcle htδ hz1 hz2
    have htx := mul_le_mul_of_nonneg_left hcle ht0
    linarith
  · have hx' : I3of w.prob A B C o < 0 := not_le.mp hx
    rw [abs_of_neg hx'] at hcpos hcle htδ hz1 hz2
    have htx := mul_le_mul_of_nonneg_left hcle ht0
    linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨δ, hδ, h⟩
  obtain ⟨A, B, C, o, -, -, -, hne⟩ :=
    h (fun _ _ => 0) (fun _ _ => 0) 0 (fun _ _ => ⟨le_refl 0, zero_le_one⟩)
      (fun _ _ => by simpa using hδ) (le_refl 0) hδ
  apply hne
  simp [I3of, contaminated, w0]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨δ, hδ, h⟩
  obtain ⟨A, B, C, o, h1, h2, h3, hne⟩ :=
    h w.prob (fun _ _ => 0) 0 (fun S o => ⟨w.nonneg S o, prob_le_one w S o⟩)
      (fun _ _ => by simpa using hδ) (le_refl 0) hδ
  refine ⟨A, B, C, o, h1, h2, h3, ?_⟩
  intro h0
  have hx : I3of w.prob A B C o = 0 := h0
  apply hne
  rw [I3of_contaminated, hx]
  simp [I3of]
