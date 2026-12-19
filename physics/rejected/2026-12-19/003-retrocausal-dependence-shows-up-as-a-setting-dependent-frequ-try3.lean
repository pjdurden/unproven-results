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
open scoped ENNReal

/-- Restricting to a positive-probability set `S` of pasts and asking whether the hidden
state lies below the rational threshold `q`, the joint frequency under kernel `K` is
strictly smaller than under kernel `K'`. -/
def ThresholdShift (μ : Measure ℝ) (K K' : Kernel ℝ ℝ) : Prop :=
  ∃ (q : ℚ) (S : Set ℝ), MeasurableSet S ∧ 0 < μ S ∧
    ∫⁻ o in S, K o (Set.Iio (q : ℝ)) ∂μ < ∫⁻ o in S, K' o (Set.Iio (q : ℝ)) ∂μ

/-- Changing one future setting, other setting fixed, strictly shifts the frequency of
some threshold event about the hidden state on some positive-probability set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB),
      ThresholdShift w.past (w.hidden a b) (w.hidden a' b)) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB),
      ThresholdShift w.past (w.hidden a b) (w.hidden a b'))

-- @@ Proof
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem measure_eq_of_Iio_rat (m m' : Measure ℝ) [IsProbabilityMeasure m]
    [IsProbabilityMeasure m']
    (h : ∀ q : ℚ, m (Set.Iio (q : ℝ)) = m' (Set.Iio (q : ℝ))) : m = m' := by
  have hA : (inferInstance : MeasurableSpace ℝ)
      = MeasurableSpace.generateFrom (⋃ a : ℚ, {Set.Iio (a : ℝ)}) :=
    (BorelSpace.measurable_eq (α := ℝ)).trans Real.borel_eq_generateFrom_Iio_rat
  have hC : ∀ s ∈ (⋃ a : ℚ, {Set.Iio (a : ℝ)}), m s = m' s := by
    intro s hs
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨r, rfl⟩ := hs
    exact h r
  exact ext_of_generate_finite _ hA Real.isPiSystem_Iio_rat hC (by simp)

theorem strict_on (μ : Measure ℝ) [IsFiniteMeasure μ] (f g : ℝ → ℝ≥0∞)
    (hf : ∀ o, f o ≤ 1) (hg : Measurable g) (S : Set ℝ) (hS : MeasurableSet S)
    (h0 : μ S ≠ 0) (hlt : ∀ o ∈ S, f o < g o) :
    ∫⁻ o in S, f o ∂μ < ∫⁻ o in S, g o ∂μ := by
  have hfin : ∫⁻ o in S, f o ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top (μ.restrict S) Set.univ) ?_
    calc ∫⁻ o in S, f o ∂μ ≤ ∫⁻ _ in S, (1 : ℝ≥0∞) ∂μ := lintegral_mono hf
      _ = μ.restrict S Set.univ := lintegral_one
  have hae : ∀ᵐ o ∂μ, o ∈ S → f o < g o := Filter.Eventually.of_forall hlt
  exact setLIntegral_strict_mono hS h0 hg hfin hae

theorem shift_of_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (K K' : Kernel ℝ ℝ)
    [IsMarkovKernel K] [IsMarkovKernel K'] (q : ℚ)
    (h : μ {o | K o (Set.Iio (q : ℝ)) < K' o (Set.Iio (q : ℝ))} ≠ 0) :
    ThresholdShift μ K K' := by
  have hfm : Measurable (fun o => K o (Set.Iio (q : ℝ))) :=
    Kernel.measurable_coe K measurableSet_Iio
  have hgm : Measurable (fun o => K' o (Set.Iio (q : ℝ))) :=
    Kernel.measurable_coe K' measurableSet_Iio
  have hS : MeasurableSet {o | K o (Set.Iio (q : ℝ)) < K' o (Set.Iio (q : ℝ))} :=
    measurableSet_lt hfm hgm
  refine ⟨q, _, hS, pos_iff_ne_zero.mpr h, ?_⟩
  exact strict_on μ (fun o => K o (Set.Iio (q : ℝ))) (fun o => K' o (Set.Iio (q : ℝ)))
    (fun o => prob_le_one) hgm _ hS h (fun o ho => ho)

theorem detect_of_ne (μ : Measure ℝ) [IsProbabilityMeasure μ] (K K' : Kernel ℝ ℝ)
    [IsMarkovKernel K] [IsMarkovKernel K'] (h : ¬ ∀ᵐ o ∂μ, K o = K' o) :
    ThresholdShift μ K K' ∨ ThresholdShift μ K' K := by
  have hq : ∃ q : ℚ, ¬ ∀ᵐ o ∂μ, K o (Set.Iio (q : ℝ)) = K' o (Set.Iio (q : ℝ)) := by
    by_contra hcon
    push_neg at hcon
    apply h
    have hall : ∀ᵐ o ∂μ, ∀ q : ℚ, K o (Set.Iio (q : ℝ)) = K' o (Set.Iio (q : ℝ)) :=
      ae_all_iff.mpr hcon
    filter_upwards [hall] with o ho
    exact measure_eq_of_Iio_rat (K o) (K' o) ho
  obtain ⟨q, hq⟩ := hq
  have hne : μ {o | ¬ (K o (Set.Iio (q : ℝ)) = K' o (Set.Iio (q : ℝ)))} ≠ 0 :=
    fun h0 => hq (ae_iff.mpr h0)
  have hsplit : μ {o | K o (Set.Iio (q : ℝ)) < K' o (Set.Iio (q : ℝ))} ≠ 0 ∨
      μ {o | K' o (Set.Iio (q : ℝ)) < K o (Set.Iio (q : ℝ))} ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hne
    refine le_antisymm ?_ (by simp)
    calc μ {o | ¬ (K o (Set.Iio (q : ℝ)) = K' o (Set.Iio (q : ℝ)))}
        ≤ μ ({o | K o (Set.Iio (q : ℝ)) < K' o (Set.Iio (q : ℝ))} ∪
            {o | K' o (Set.Iio (q : ℝ)) < K o (Set.Iio (q : ℝ))}) := by
          apply measure_mono
          intro o ho
          exact lt_or_gt_of_ne ho
      _ ≤ _ := measure_union_le _ _
      _ = 0 := by rw [hc.1, hc.2, add_zero]
  rcases hsplit with h1 | h1
  · exact Or.inl (shift_of_pos μ K K' q h1)
  · exact Or.inr (shift_of_pos μ K' K q h1)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  haveI := w.past_prob
  rcases hw with ⟨a, a', b, h⟩ | ⟨a, b, b', h⟩
  · haveI := w.hidden_markov a b
    haveI := w.hidden_markov a' b
    rcases detect_of_ne w.past _ _ h with h1 | h1
    · exact Or.inl ⟨a, a', b, h1⟩
    · exact Or.inl ⟨a', a, b, h1⟩
  · haveI := w.hidden_markov a b
    haveI := w.hidden_markov a b'
    rcases detect_of_ne w.past _ _ h with h1 | h1
    · exact Or.inr ⟨a, b, b', h1⟩
    · exact Or.inr ⟨a, b', b, h1⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkW (fun _ => Kernel.const ℝ (Measure.dirac (0 : ℝ)))
    (fun _ => (inferInstance : IsMarkovKernel
      (Kernel.const ℝ (Measure.dirac (0 : ℝ))))), ?_⟩
  rintro (⟨a, a', b, q, S, -, -, hlt⟩ | ⟨a, b, b', q, S, -, -, hlt⟩)
  · exact lt_irrefl _ hlt
  · exact lt_irrefl _ hlt
