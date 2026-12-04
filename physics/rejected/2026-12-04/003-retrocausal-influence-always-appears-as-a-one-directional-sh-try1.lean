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

/-- Chance, given the past `o`, that the hidden variable lies below the rational
threshold `q`, when the settings are `a` and `b`. -/
def belowChance (w : World) (a : Fin w.sA) (b : Fin w.sB) (q : ℚ) (o : ℝ) : ENNReal :=
  w.hidden a b o (Set.Iio (q : ℝ))

/-- Some single rational threshold question about the hidden state has its chance
strictly raised by switching one wing's future setting (other setting fixed),
on a non-null set of pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (q : ℚ),
      w.past {o | belowChance w a b q o < belowChance w a' b q o} ≠ 0) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (q : ℚ),
      w.past {o | belowChance w a b q o < belowChance w a b' q o} ≠ 0)

-- @@ Proof
open MeasureTheory ProbabilityTheory

lemma wild_isPiSystem_Iio_rat : IsPiSystem (⋃ a : ℚ, {Set.Iio (a : ℝ)}) := by
  intro s hs t ht _
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs ht ⊢
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  refine ⟨min a b, ?_⟩
  ext x
  simp [Set.mem_Iio, lt_min_iff]

lemma wild_measure_eq_of_Iio_rat (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ q : ℚ, μ (Set.Iio (q : ℝ)) = ν (Set.Iio (q : ℝ))) : μ = ν := by
  refine MeasureTheory.ext_of_generate_finite (⋃ a : ℚ, {Set.Iio (a : ℝ)}) ?_
    wild_isPiSystem_Iio_rat ?_ ?_
  · exact (BorelSpace.measurable_eq).trans Real.borel_eq_generateFrom_Iio_rat
  · intro s hs
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨q, rfl⟩ := hs
    exact h q
  · simp [measure_univ]

lemma wild_key {μ ν : ℝ → Measure ℝ} (P : Measure ℝ)
    (hμ : ∀ o, IsProbabilityMeasure (μ o)) (hν : ∀ o, IsProbabilityMeasure (ν o))
    (h : ¬ ∀ᵐ o ∂P, μ o = ν o) :
    ∃ q : ℚ, P {o | μ o (Set.Iio (q : ℝ)) < ν o (Set.Iio (q : ℝ))} ≠ 0 ∨
      P {o | ν o (Set.Iio (q : ℝ)) < μ o (Set.Iio (q : ℝ))} ≠ 0 := by
  by_contra hc
  have hc' : ∀ q : ℚ, P {o | μ o (Set.Iio (q : ℝ)) < ν o (Set.Iio (q : ℝ))} = 0 ∧
      P {o | ν o (Set.Iio (q : ℝ)) < μ o (Set.Iio (q : ℝ))} = 0 := by
    intro q
    by_contra hq
    apply hc
    refine ⟨q, ?_⟩
    by_contra hn
    apply hq
    rw [not_or, not_not, not_not] at hn
    exact hn
  apply h
  have h1 : ∀ᵐ o ∂P, ∀ q : ℚ, μ o (Set.Iio (q : ℝ)) = ν o (Set.Iio (q : ℝ)) := by
    rw [ae_all_iff]
    intro q
    obtain ⟨c1, c2⟩ := hc' q
    have e1 : ∀ᵐ o ∂P, ¬ (μ o (Set.Iio (q : ℝ)) < ν o (Set.Iio (q : ℝ))) := by
      rw [ae_iff]
      simp only [not_not]
      exact c1
    have e2 : ∀ᵐ o ∂P, ¬ (ν o (Set.Iio (q : ℝ)) < μ o (Set.Iio (q : ℝ))) := by
      rw [ae_iff]
      simp only [not_not]
      exact c2
    filter_upwards [e1, e2] with o g1 g2
    exact le_antisymm (not_lt.1 g2) (not_lt.1 g1)
  filter_upwards [h1] with o ho
  have := hμ o
  have := hν o
  exact wild_measure_eq_of_Iio_rat _ _ ho

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  rcases hw with ⟨a, a', b, h⟩ | ⟨a, b, b', h⟩
  · obtain ⟨q, hq | hq⟩ := wild_key (μ := fun o => w.hidden a b o)
      (ν := fun o => w.hidden a' b o) w.past
      (fun o => by have := w.hidden_markov a b; infer_instance)
      (fun o => by have := w.hidden_markov a' b; infer_instance) h
    · exact Or.inl ⟨a, a', b, q, hq⟩
    · exact Or.inl ⟨a', a, b, q, hq⟩
  · obtain ⟨q, hq | hq⟩ := wild_key (μ := fun o => w.hidden a b o)
      (ν := fun o => w.hidden a b' o) w.past
      (fun o => by have := w.hidden_markov a b; infer_instance)
      (fun o => by have := w.hidden_markov a b'; infer_instance) h
    · exact Or.inr ⟨a, b, b', q, hq⟩
    · exact Or.inr ⟨a, b', b, q, hq⟩

lemma wild_needs_aux (w : World) (hA : ∀ a a' b, w.hidden a b = w.hidden a' b)
    (hB : ∀ a b b', w.hidden a b = w.hidden a b') : ¬ Result w := by
  rintro (⟨a, a', b, q, h⟩ | ⟨a, b, b', q, h⟩)
  · apply h
    simp [belowChance, hA a a' b]
  · apply h
    simp [belowChance, hB a b b']

theorem needs : ∃ w, ¬ Result w :=
  ⟨mkW (fun _ => Kernel.const ℝ (Measure.dirac (0 : ℝ)))
      (fun _ => (inferInstance : IsMarkovKernel
        (Kernel.const ℝ (Measure.dirac (0 : ℝ))))),
    wild_needs_aux _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hr
  rcases hr with ⟨a, a', b, q, h⟩ | ⟨a, b, b', q, h⟩
  · refine Or.inl ⟨a, a', b, fun hae => h ?_⟩
    refine measure_mono_null ?_ (ae_iff.1 hae)
    intro o ho
    show ¬ (w.hidden a b o = w.hidden a' b o)
    intro heq
    have ho' : w.hidden a b o (Set.Iio (q : ℝ)) < w.hidden a' b o (Set.Iio (q : ℝ)) := ho
    rw [heq] at ho'
    exact lt_irrefl _ ho'
  · refine Or.inr ⟨a, b, b', fun hae => h ?_⟩
    refine measure_mono_null ?_ (ae_iff.1 hae)
    intro o ho
    show ¬ (w.hidden a b o = w.hidden a b' o)
    intro heq
    have ho' : w.hidden a b o (Set.Iio (q : ℝ)) < w.hidden a b' o (Set.Iio (q : ℝ)) := ho
    rw [heq] at ho'
    exact lt_irrefl _ ho'
