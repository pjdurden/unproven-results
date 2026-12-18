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

/-- The settings ignore the complete past, and every setting pair has positive chance. -/
def FullyRandomSettings (w : World) : Prop :=
  ∃ q : PMF (Fin w.sA × Fin w.sB), (∀ s, q s ≠ 0) ∧ ∀ᵐ o ∂w.past, w.choose o = q

/-- Measurement independence given the past: one setting-independent conditional law
`κ` of the hidden state reproduces every realized joint frequency of
(past in T, settings (a,b), hidden state in S). -/
def MeasurementIndependent (w : World) : Prop :=
  ∃ κ : Kernel ℝ ℝ, ∀ (a : Fin w.sA) (b : Fin w.sB) (T S : Set ℝ),
    MeasurableSet T → MeasurableSet S →
      ∫⁻ o in T, w.choose o (a, b) * w.hidden a b o S ∂w.past
        = ∫⁻ o in T, w.choose o (a, b) * κ o S ∂w.past

def Result (w : World) : Prop :=
  FullyRandomSettings w → ¬ MeasurementIndependent w

-- @@ Proof
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hF hM
  obtain ⟨q, hq, hfree⟩ := hF
  obtain ⟨κ, hsc⟩ := hM
  have := w.past_prob
  -- steps 2 and 3
  have step1 : ∀ (a : Fin w.sA) (b : Fin w.sB) (S : Set ℝ), MeasurableSet S →
      ∀ᵐ o ∂w.past, w.hidden a b o S = κ o S := by
    intro a b S hS
    have hf : Measurable (fun o => w.choose o (a, b) * w.hidden a b o S) :=
      (w.choose_meas a b).mul (Kernel.measurable_coe _ hS)
    have hg : Measurable (fun o => w.choose o (a, b) * κ o S) :=
      (w.choose_meas a b).mul (Kernel.measurable_coe _ hS)
    have hae := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg
      (fun T hT _ => hsc a b T S hT hS)
    filter_upwards [hae, hfree] with o ho hfo
    have ho' : w.choose o (a, b) * w.hidden a b o S = w.choose o (a, b) * κ o S := ho
    rw [hfo] at ho'
    have h0 : q (a, b) ≠ 0 := hq (a, b)
    have ht : q (a, b) ≠ ⊤ := PMF.apply_ne_top q (a, b)
    exact (ENNReal.mul_right_inj h0 ht).1 ho'
  -- step 4
  have step2 : ∀ (a : Fin w.sA) (b : Fin w.sB), ∀ᵐ o ∂w.past, w.hidden a b o = κ o := by
    intro a b
    have h : ∀ᵐ o ∂w.past, ∀ p r : ℚ,
        w.hidden a b o (Set.Ioo (p : ℝ) (r : ℝ)) = κ o (Set.Ioo (p : ℝ) (r : ℝ)) := by
      rw [ae_all_iff]
      intro p
      rw [ae_all_iff]
      intro r
      exact step1 a b _ measurableSet_Ioo
    have := w.hidden_markov a b
    filter_upwards [h] with o ho
    exact Real.measure_ext_Ioo_rat ho
  -- step 5
  rcases hH with ⟨a, a', b, h⟩ | ⟨a, b, b', h⟩
  · apply h
    filter_upwards [step2 a b, step2 a' b] with o h1 h2
    rw [h1, h2]
  · apply h
    filter_upwards [step2 a b, step2 a b'] with o h1 h2
    rw [h1, h2]

/-- A world with a single setting on each wing. -/
def w1 : World where
  hiddenAt := ⟨0, 0, 0, 0⟩
  measA := ⟨2, 1, 0, 0⟩
  measB := ⟨2, -1, 0, 0⟩
  hidden_before_A := by norm_num [Precedes]
  hidden_before_B := by norm_num [Precedes]
  spacelike := by norm_num [Spacelike]
  dA := 1
  dB := 1
  sA := 1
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
  hidden := fun _ _ => Kernel.const ℝ (Measure.dirac (0 : ℝ))
  hidden_markov := fun _ _ => inferInstance
  respond := fun _ _ _ => PMF.pure (0, 0)
  respond_meas := fun _ _ _ _ => measurable_const
  agrees := by
    intro a b x y
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    obtain rfl : x = 0 := Subsingleton.elim _ _
    obtain rfl : y = 0 := Subsingleton.elim _ _
    simp [born_one, Kernel.const_apply]

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w1, ?_⟩
  unfold Result FullyRandomSettings MeasurementIndependent
  intro h
  refine h ⟨(PMF.pure ((0 : Fin 1), (0 : Fin 1)) : PMF (Fin 1 × Fin 1)), ?_,
    Filter.Eventually.of_forall (fun _ => rfl)⟩
    ⟨Kernel.const ℝ (Measure.dirac (0 : ℝ)), fun _ _ _ _ _ _ => rfl⟩
  show ∀ s : Fin 1 × Fin 1, (PMF.pure ((0 : Fin 1), (0 : Fin 1))) s ≠ 0
  intro s
  rw [Subsingleton.elim s ((0 : Fin 1), (0 : Fin 1))]
  simp [PMF.pure_apply]
