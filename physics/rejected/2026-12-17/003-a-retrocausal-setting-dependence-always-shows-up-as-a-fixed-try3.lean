-- @@ Hyp
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder

/-- Events of Minkowski spacetime, in units with c = 1. -/
structure Event : Type where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

/-- `p` lies strictly in the causal past of `q`. -/
def Precedes (p q : Event) : Prop :=
  p.t < q.t ∧
    (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 + (q.z - p.z) ^ 2 ≤ (q.t - p.t) ^ 2

/-- `p` and `q` are spacelike separated. -/
def Spacelike (p q : Event) : Prop :=
  (q.t - p.t) ^ 2 < (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 + (q.z - p.z) ^ 2

/-- Born probability of the product effect `E` on one part and `F` on the other. -/
def born {m n : Type} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) (E : Matrix m m ℂ) (F : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (ρ * Matrix.kroneckerMap (fun u v => u * v) E F)).re

/-- A hidden state account of a two-wing quantum experiment.
Pasts and hidden states are coded by reals (every standard Borel space embeds in ℝ).
The setting of each measurement is fixed at the measurement event itself. -/
structure World : Type where
  /-- event at which the hidden state is located -/
  hiddenAt : Event
  measA : Event
  measB : Event
  hidden_before_A : Precedes hiddenAt measA
  hidden_before_B : Precedes hiddenAt measB
  spacelike : Spacelike measA measB
  /-- Hilbert space dimensions of the two parts -/
  dA : ℕ
  dB : ℕ
  /-- numbers of settings -/
  sA : ℕ
  sB : ℕ
  /-- numbers of outcomes -/
  kA : ℕ
  kB : ℕ
  /-- the prepared quantum state -/
  rho : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  rho_pos : rho.PosSemidef
  rho_trace : rho.trace = 1
  /-- the measurement performed on each wing for each setting -/
  effA : Fin sA → Fin kA → Matrix (Fin dA) (Fin dA) ℂ
  effB : Fin sB → Fin kB → Matrix (Fin dB) (Fin dB) ℂ
  effA_pos : ∀ a x, (effA a x).PosSemidef
  effB_pos : ∀ b y, (effB b y).PosSemidef
  effA_sum : ∀ a, ∑ x, effA a x = 1
  effB_sum : ∀ b, ∑ y, effB b y = 1
  /-- distribution of the complete past of the experiment -/
  past : Measure ℝ
  past_prob : IsProbabilityMeasure past
  /-- how settings are chosen given the past (they may be correlated with it) -/
  choose : ℝ → PMF (Fin sA × Fin sB)
  choose_meas : ∀ a b, Measurable (fun o => choose o (a, b))
  /-- law of the hidden state, given the past, were the settings set to `a`, `b` -/
  hidden : Fin sA → Fin sB → Kernel ℝ ℝ
  hidden_markov : ∀ a b, IsMarkovKernel (hidden a b)
  /-- outcome chances given the hidden state and the settings -/
  respond : ℝ → Fin sA → Fin sB → PMF (Fin kA × Fin kB)
  respond_meas : ∀ a b x y, Measurable (fun l => respond l a b (x, y))
  /-- observed statistics agree with quantum mechanics -/
  agrees : ∀ a b x y,
    ∫⁻ o, choose o (a, b) * ∫⁻ l, respond l a b (x, y) ∂(hidden a b o) ∂past
      = (∫⁻ o, choose o (a, b) ∂past)
          * ENNReal.ofReal (born rho (effA a x) (effB b y))

/-- No action at a distance: given the hidden state, outcome chances factorize and
each depends only on the local setting. Not assumed of a `World`. -/
def LocallyCausal (w : World) : Prop :=
  ∃ (pA : ℝ → Fin w.sA → PMF (Fin w.kA)) (pB : ℝ → Fin w.sB → PMF (Fin w.kB)),
    ∀ l a b x y, w.respond l a b (x, y) = pA l a x * pB l b y

/-- Settings are independent of the past (no superdeterminism).
Not assumed of a `World`. -/
def FreeSettings (w : World) : Prop :=
  ∃ q : PMF (Fin w.sA × Fin w.sB), ∀ᵐ o ∂w.past, w.choose o = q

/-- Retrocausality: the hidden state depends on the setting of a measurement in its
future. With the complete past and the other setting held fixed, changing one future
setting changes the law of the hidden state, for a non-null set of pasts. -/
def Hypothesis (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o)

theorem born_one :
    born (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) 1 1 = 1 := by
  unfold born
  rw [Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]

/-- A simple family of worlds used to show consistency and contingency. -/
def mkW (K : Fin 2 → Kernel ℝ ℝ) (hK : ∀ a, IsMarkovKernel (K a)) : World where
  hiddenAt := ⟨0, 0, 0, 0⟩
  measA := ⟨2, 1, 0, 0⟩
  measB := ⟨2, -1, 0, 0⟩
  hidden_before_A := by norm_num [Precedes]
  hidden_before_B := by norm_num [Precedes]
  spacelike := by norm_num [Spacelike]
  dA := 1
  dB := 1
  sA := 2
  sB := 1
  kA := 1
  kB := 1
  rho := 1
  rho_pos := Matrix.PosSemidef.one
  rho_trace := by simp
  effA := fun _ _ => 1
  effB := fun _ _ => 1
  effA_pos := fun _ _ => Matrix.PosSemidef.one
  effB_pos := fun _ _ => Matrix.PosSemidef.one
  effA_sum := by intro a; simp
  effB_sum := by intro b; simp
  past := Measure.dirac 0
  past_prob := inferInstance
  choose := fun _ => PMF.pure (0, 0)
  choose_meas := fun _ _ => measurable_const
  hidden := fun a _ => K a
  hidden_markov := fun a _ => hK a
  respond := fun _ _ _ => PMF.pure (0, 0)
  respond_meas := fun _ _ _ _ => measurable_const
  agrees := by
    intro a b x y
    haveI := hK a
    obtain rfl : x = 0 := Subsingleton.elim _ _
    obtain rfl : y = 0 := Subsingleton.elim _ _
    simp [born_one]

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨mkW (fun a => Kernel.const ℝ (Measure.dirac (if a = 0 then (0 : ℝ) else 1)))
    (fun a => (inferInstance : IsMarkovKernel
      (Kernel.const ℝ (Measure.dirac (if a = 0 then (0 : ℝ) else 1))))), ?_⟩
  refine Or.inl ⟨(0 : Fin 2), (1 : Fin 2), (0 : Fin 1), ?_⟩
  intro h
  have h' : ∀ᵐ _o ∂(Measure.dirac (0 : ℝ)),
      (Measure.dirac (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) : Measure ℝ)
        = Measure.dirac (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) := h
  obtain ⟨_, e⟩ := h'.exists
  rw [if_pos rfl, if_neg (by decide)] at e
  have e2 := congrArg (fun m : Measure ℝ => m {(0 : ℝ)}) e
  simp [Measure.dirac_apply, Set.indicator] at e2

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨mkW (fun _ => Kernel.const ℝ (Measure.dirac (0 : ℝ)))
    (fun _ => (inferInstance : IsMarkovKernel
      (Kernel.const ℝ (Measure.dirac (0 : ℝ))))), ?_⟩
  rintro (⟨a, a', b, h⟩ | ⟨a, b, b', h⟩)
  · exact h (Filter.Eventually.of_forall (fun _ => rfl))
  · exact h (Filter.Eventually.of_forall (fun _ => rfl))

-- @@ Stmt
open MeasureTheory ProbabilityTheory

/-- On a set of pasts of positive probability, the chance that the hidden state lies in the
rational window `(p, q)` is at least `1/n` larger under law `ν` than under law `μ`. -/
def ShiftWitness (P : Measure ℝ) (μ ν : ℝ → Measure ℝ) : Prop :=
  ∃ (p q : ℚ) (n : ℕ),
    0 < P {o : ℝ | μ o (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹ ≤ ν o (Set.Ioo (p : ℝ) q)}

/-- Changing one wing's setting (the other fixed) raises the chance of some rational window
of hidden-state values by a fixed margin on a non-null set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ShiftWitness w.past (fun o => w.hidden a b o) (fun o => w.hidden a' b o)) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ShiftWitness w.past (fun o => w.hidden a b o) (fun o => w.hidden a b' o))

-- @@ Proof
open MeasureTheory ProbabilityTheory

lemma key {P : Measure ℝ} (μ ν : ℝ → Measure ℝ)
    (hμ : ∀ o, IsProbabilityMeasure (μ o)) (hν : ∀ o, IsProbabilityMeasure (ν o))
    (h : ¬ ∀ᵐ o ∂P, μ o = ν o) :
    ShiftWitness P μ ν ∨ ShiftWitness P ν μ := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  unfold ShiftWitness at h1 h2
  push_neg at h1 h2
  apply h
  have e1 : ∀ (p q : ℚ) (n : ℕ), ∀ᵐ o ∂P,
      ¬ (μ o (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹ ≤ ν o (Set.Ioo (p : ℝ) q)) := by
    intro p q n
    rw [ae_iff]
    simpa only [not_not] using nonpos_iff_eq_zero.1 (h1 p q n)
  have e2 : ∀ (p q : ℚ) (n : ℕ), ∀ᵐ o ∂P,
      ¬ (ν o (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹ ≤ μ o (Set.Ioo (p : ℝ) q)) := by
    intro p q n
    rw [ae_iff]
    simpa only [not_not] using nonpos_iff_eq_zero.1 (h2 p q n)
  have hall : ∀ᵐ o ∂P, ∀ (p q : ℚ) (n : ℕ),
      ¬ (μ o (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹ ≤ ν o (Set.Ioo (p : ℝ) q)) ∧
      ¬ (ν o (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹ ≤ μ o (Set.Ioo (p : ℝ) q)) :=
    ae_all_iff.2 (fun p => ae_all_iff.2 (fun q => ae_all_iff.2
      (fun n => (e1 p q n).and (e2 p q n))))
  filter_upwards [hall] with o ho
  haveI := hμ o
  haveI := hν o
  apply Real.measure_ext_Ioo_rat
  intro p q
  rcases lt_trichotomy (μ o (Set.Ioo (p : ℝ) q)) (ν o (Set.Ioo (p : ℝ) q)) with hlt | heq | hgt
  · exfalso
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hlt).ne'
    apply (ho p q n).1
    calc μ o (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹
        ≤ μ o (Set.Ioo (p : ℝ) q) + (ν o (Set.Ioo (p : ℝ) q) - μ o (Set.Ioo (p : ℝ) q)) :=
          add_le_add le_rfl hn.le
      _ = ν o (Set.Ioo (p : ℝ) q) := add_tsub_cancel_of_le hlt.le
  · exact heq
  · exfalso
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hgt).ne'
    apply (ho p q n).2
    calc ν o (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹
        ≤ ν o (Set.Ioo (p : ℝ) q) + (μ o (Set.Ioo (p : ℝ) q) - ν o (Set.Ioo (p : ℝ) q)) :=
          add_le_add le_rfl hn.le
      _ = μ o (Set.Ioo (p : ℝ) q) := add_tsub_cancel_of_le hgt.le

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  rcases hw with ⟨a, a', b, h⟩ | ⟨a, b, b', h⟩
  · haveI := w.hidden_markov a b
    haveI := w.hidden_markov a' b
    rcases key (fun o => w.hidden a b o) (fun o => w.hidden a' b o)
        (fun _ => inferInstance) (fun _ => inferInstance) h with k | k
    · exact Or.inl ⟨a, a', b, k⟩
    · exact Or.inl ⟨a', a, b, k⟩
  · haveI := w.hidden_markov a b
    haveI := w.hidden_markov a b'
    rcases key (fun o => w.hidden a b o) (fun o => w.hidden a b' o)
        (fun _ => inferInstance) (fun _ => inferInstance) h with k | k
    · exact Or.inr ⟨a, b, b', k⟩
    · exact Or.inr ⟨a, b', b, k⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkW (fun _ => Kernel.const ℝ (Measure.dirac (0 : ℝ)))
    (fun _ => (inferInstance : IsMarkovKernel
      (Kernel.const ℝ (Measure.dirac (0 : ℝ))))), ?_⟩
  have hempty : ∀ (p q : ℚ) (n : ℕ),
      {o : ℝ | (Measure.dirac (0 : ℝ)) (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹
        ≤ (Measure.dirac (0 : ℝ)) (Set.Ioo (p : ℝ) q)} = ∅ := by
    intro p q n
    ext o
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact ENNReal.lt_add_right (measure_ne_top _ _)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  rintro (⟨a, a', b, p, q, n, h⟩ | ⟨a, b, b', p, q, n, h⟩)
  · change 0 < (Measure.dirac (0 : ℝ))
      {o : ℝ | (Measure.dirac (0 : ℝ)) (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹
        ≤ (Measure.dirac (0 : ℝ)) (Set.Ioo (p : ℝ) q)} at h
    rw [hempty p q n, measure_empty] at h
    exact lt_irrefl _ h
  · change 0 < (Measure.dirac (0 : ℝ))
      {o : ℝ | (Measure.dirac (0 : ℝ)) (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹
        ≤ (Measure.dirac (0 : ℝ)) (Set.Ioo (p : ℝ) q)} at h
    rw [hempty p q n, measure_empty] at h
    exact lt_irrefl _ h

lemma witness_ne {P : Measure ℝ} (μ ν : ℝ → Measure ℝ)
    (hν : ∀ o, IsProbabilityMeasure (ν o)) (k : ShiftWitness P μ ν) :
    ¬ ∀ᵐ o ∂P, μ o = ν o := by
  obtain ⟨p, q, n, h⟩ := k
  intro hae
  have hz : P {o : ℝ | μ o (Set.Ioo (p : ℝ) q) + ((n : ENNReal))⁻¹
      ≤ ν o (Set.Ioo (p : ℝ) q)} = 0 := by
    apply measure_mono_null _ (ae_iff.1 hae)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro e
    rw [e] at ho
    haveI := hν o
    exact absurd ho (not_le.2 (ENNReal.lt_add_right (measure_ne_top _ _)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))))
  rw [hz] at h
  exact lt_irrefl _ h

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w (⟨a, a', b, k⟩ | ⟨a, b, b', k⟩)
  · haveI := w.hidden_markov a' b
    exact Or.inl ⟨a, a', b, witness_ne _ _ (fun _ => inferInstance) k⟩
  · haveI := w.hidden_markov a b'
    exact Or.inr ⟨a, b, b', witness_ne _ _ (fun _ => inferInstance) k⟩
