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

/-- Some switch of one wing's future setting strictly changes the joint probability
that the complete past lies in a measurable set `S` and the hidden variable lies
below a rational threshold `q`. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB) (S : Set ℝ) (q : ℚ), MeasurableSet S ∧
      ∫⁻ o in S, w.hidden a b o (Set.Iio (q : ℝ)) ∂w.past
        < ∫⁻ o in S, w.hidden a' b o (Set.Iio (q : ℝ)) ∂w.past) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB) (S : Set ℝ) (q : ℚ), MeasurableSet S ∧
      ∫⁻ o in S, w.hidden a b o (Set.Iio (q : ℝ)) ∂w.past
        < ∫⁻ o in S, w.hidden a b' o (Set.Iio (q : ℝ)) ∂w.past)

-- @@ Proof
open MeasureTheory ProbabilityTheory
open scoped ENNReal

open Real in
lemma wild_ext_rat (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ q : ℚ, μ (Set.Iio (q : ℝ)) = ν (Set.Iio (q : ℝ))) : μ = ν := by
  refine MeasureTheory.ext_of_generate_finite (⋃ a : ℚ, {Set.Iio (a : ℝ)})
    ((BorelSpace.measurable_eq (α := ℝ)).trans borel_eq_generateFrom_Iio_rat)
    isPiSystem_Iio_rat ?_ ?_
  · intro s hs
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨q, rfl⟩ := hs
    exact h q
  · simp

lemma wild_exists_rat (P : Measure ℝ) (κ η : Kernel ℝ ℝ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ¬ ∀ᵐ o ∂P, κ o = η o) :
    ∃ q : ℚ, ¬ ∀ᵐ o ∂P, κ o (Set.Iio (q : ℝ)) = η o (Set.Iio (q : ℝ)) := by
  by_contra hq
  apply h
  have hq' : ∀ q : ℚ, ∀ᵐ o ∂P, κ o (Set.Iio (q : ℝ)) = η o (Set.Iio (q : ℝ)) :=
    fun q => by
      by_contra hc
      exact hq ⟨q, hc⟩
  have hall := ae_all_iff.2 hq'
  filter_upwards [hall] with o ho
  exact wild_ext_rat _ _ ho

lemma wild_strict (P : Measure ℝ) [IsFiniteMeasure P] (f g : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) (hf1 : ∀ o, f o ≤ 1) (hg1 : ∀ o, g o ≤ 1)
    (h : ¬ ∀ᵐ o ∂P, f o = g o) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      ((∫⁻ o in S, f o ∂P < ∫⁻ o in S, g o ∂P) ∨
        (∫⁻ o in S, g o ∂P < ∫⁻ o in S, f o ∂P)) := by
  rw [ae_iff] at h
  have hsplit : {o | ¬ f o = g o} = {o | f o < g o} ∪ {o | g o < f o} := by
    ext o
    simp only [Set.mem_setOf_eq, Set.mem_union]
    exact ⟨fun hne => lt_or_gt_of_ne hne,
      fun h' => h'.elim ne_of_lt (fun h'' => (ne_of_lt h'').symm)⟩
  rw [hsplit] at h
  have fin : ∀ (u : ℝ → ℝ≥0∞), (∀ o, u o ≤ 1) → ∀ S : Set ℝ,
      ∫⁻ o in S, u o ∂P ≠ ∞ := by
    intro u hu S
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in S, (1 : ℝ≥0∞) ∂P) ?_ (lintegral_mono hu)
    rw [setLIntegral_const, one_mul]
    exact measure_ne_top _ _
  by_cases h1 : P {o | f o < g o} = 0
  · have h2 : P {o | g o < f o} ≠ 0 := by
      intro h2
      exact h (measure_union_null h1 h2)
    refine ⟨{o | g o < f o}, measurableSet_lt hg hf, Or.inr ?_⟩
    have hfi := fin g hg1 {o | g o < f o}
    refine setLIntegral_strict_mono (measurableSet_lt hg hf) h2 ?_ ?_ ?_
    all_goals first
      | exact hf
      | exact hf.aemeasurable
      | exact hfi
      | exact Filter.Eventually.of_forall (fun x hx => hx)
      | exact ae_of_all _ (fun x hx => hx)
  · refine ⟨{o | f o < g o}, measurableSet_lt hf hg, Or.inl ?_⟩
    have hfi := fin f hf1 {o | f o < g o}
    refine setLIntegral_strict_mono (measurableSet_lt hf hg) h1 ?_ ?_ ?_
    all_goals first
      | exact hg
      | exact hg.aemeasurable
      | exact hfi
      | exact Filter.Eventually.of_forall (fun x hx => hx)
      | exact ae_of_all _ (fun x hx => hx)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  haveI := w.past_prob
  rcases h with ⟨a, a', b, h⟩ | ⟨a, b, b', h⟩
  · haveI := w.hidden_markov a b
    haveI := w.hidden_markov a' b
    obtain ⟨q, hq⟩ := wild_exists_rat w.past _ _ h
    obtain ⟨S, hS, h1 | h1⟩ := wild_strict w.past
      (fun o => w.hidden a b o (Set.Iio (q : ℝ)))
      (fun o => w.hidden a' b o (Set.Iio (q : ℝ)))
      (Kernel.measurable_coe _ measurableSet_Iio)
      (Kernel.measurable_coe _ measurableSet_Iio)
      (fun _ => prob_le_one) (fun _ => prob_le_one) hq
    · exact Or.inl ⟨a, a', b, S, q, hS, h1⟩
    · exact Or.inl ⟨a', a, b, S, q, hS, h1⟩
  · haveI := w.hidden_markov a b
    haveI := w.hidden_markov a b'
    obtain ⟨q, hq⟩ := wild_exists_rat w.past _ _ h
    obtain ⟨S, hS, h1 | h1⟩ := wild_strict w.past
      (fun o => w.hidden a b o (Set.Iio (q : ℝ)))
      (fun o => w.hidden a b' o (Set.Iio (q : ℝ)))
      (Kernel.measurable_coe _ measurableSet_Iio)
      (Kernel.measurable_coe _ measurableSet_Iio)
      (fun _ => prob_le_one) (fun _ => prob_le_one) hq
    · exact Or.inr ⟨a, b, b', S, q, hS, h1⟩
    · exact Or.inr ⟨a, b', b, S, q, hS, h1⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkW (fun _ => Kernel.const ℝ (Measure.dirac (0 : ℝ)))
    (fun _ => (inferInstance : IsMarkovKernel
      (Kernel.const ℝ (Measure.dirac (0 : ℝ))))), ?_⟩
  rintro (⟨a, a', b, S, q, _, h⟩ | ⟨a, b, b', S, q, _, h⟩)
  · first
      | exact lt_irrefl _ h
      | simp [mkW] at h
  · first
      | exact lt_irrefl _ h
      | simp [mkW] at h
