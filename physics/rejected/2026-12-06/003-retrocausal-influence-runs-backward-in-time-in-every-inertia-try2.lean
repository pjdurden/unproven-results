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

/-- `q` is strictly later than `p` in every inertial frame: for every boost velocity
`u` with `|u| < 1`, the boosted time difference `γ (Δt - u·Δr)` is positive
(γ > 0, so only the sign of `Δt - u·Δr` matters). -/
def LaterInEveryFrame (p q : Event) : Prop :=
  ∀ u1 u2 u3 : ℝ, u1 ^ 2 + u2 ^ 2 + u3 ^ 2 < 1 →
    (q.t - p.t) - (u1 * (q.x - p.x) + u2 * (q.y - p.y) + u3 * (q.z - p.z)) > 0

/-- One wing's measurement is later than the hidden-state event in every inertial frame,
and with the other setting fixed, no setting-free law of the hidden state reproduces
the laws for all settings of that wing. -/
def Result (w : World) : Prop :=
  (LaterInEveryFrame w.hiddenAt w.measA ∧
      ∃ b : Fin w.sB, ∀ K : Kernel ℝ ℝ, ∃ a : Fin w.sA,
        ¬ ∀ᵐ o ∂w.past, w.hidden a b o = K o) ∨
  (LaterInEveryFrame w.hiddenAt w.measB ∧
      ∃ a : Fin w.sA, ∀ K : Kernel ℝ ℝ, ∃ b : Fin w.sB,
        ¬ ∀ᵐ o ∂w.past, w.hidden a b o = K o)

-- @@ Proof
open MeasureTheory ProbabilityTheory

lemma boost_pos (T X Y Z u1 u2 u3 : ℝ) (hT : 0 < T)
    (hd : X ^ 2 + Y ^ 2 + Z ^ 2 ≤ T ^ 2) (hu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 < 1) :
    T - (u1 * X + u2 * Y + u3 * Z) > 0 := by
  have cs : (u1 * X + u2 * Y + u3 * Z) ^ 2
      ≤ (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (X ^ 2 + Y ^ 2 + Z ^ 2) := by
    nlinarith [sq_nonneg (u1 * Y - u2 * X), sq_nonneg (u1 * Z - u3 * X),
      sq_nonneg (u2 * Z - u3 * Y)]
  have hn : 0 ≤ u1 ^ 2 + u2 ^ 2 + u3 ^ 2 := by positivity
  have h2 : (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (X ^ 2 + Y ^ 2 + Z ^ 2)
      ≤ (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * T ^ 2 := mul_le_mul_of_nonneg_left hd hn
  have h3 : (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * T ^ 2 < T ^ 2 := by
    have hT2 := pow_pos hT 2
    nlinarith
  have hs : (u1 * X + u2 * Y + u3 * Z) ^ 2 < T ^ 2 := by linarith
  have key : ∀ s : ℝ, s ^ 2 < T ^ 2 → T - s > 0 := by
    intro s hs'
    nlinarith
  exact key _ hs

lemma later_of_precedes {p q : Event} (h : Precedes p q) : LaterInEveryFrame p q := by
  obtain ⟨h1, h2⟩ := h
  intro u1 u2 u3 hu
  exact boost_pos _ _ _ _ u1 u2 u3 (sub_pos.mpr h1) h2 hu

lemma split {μ : Measure ℝ} {f g : ℝ → Measure ℝ} (K : ℝ → Measure ℝ)
    (h : ¬ ∀ᵐ o ∂μ, f o = g o) :
    (¬ ∀ᵐ o ∂μ, f o = K o) ∨ (¬ ∀ᵐ o ∂μ, g o = K o) := by
  by_cases hf : ∀ᵐ o ∂μ, f o = K o
  · right
    intro hg
    apply h
    filter_upwards [hf, hg] with o h1 h2
    rw [h1, h2]
  · left
    exact hf

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  rcases h with ⟨a, a', b, hab⟩ | ⟨a, b, b', hab⟩
  · left
    refine ⟨later_of_precedes w.hidden_before_A, b, fun K => ?_⟩
    rcases split (fun o => K o) hab with h1 | h2
    · exact ⟨a, h1⟩
    · exact ⟨a', h2⟩
  · right
    refine ⟨later_of_precedes w.hidden_before_B, a, fun K => ?_⟩
    rcases split (fun o => K o) hab with h1 | h2
    · exact ⟨b, h1⟩
    · exact ⟨b', h2⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkW (fun _ => Kernel.const ℝ (Measure.dirac (0 : ℝ)))
    (fun _ => (inferInstance : IsMarkovKernel
      (Kernel.const ℝ (Measure.dirac (0 : ℝ))))), ?_⟩
  rintro (⟨_, b, hK⟩ | ⟨_, a, hK⟩)
  · obtain ⟨a, ha⟩ := hK (Kernel.const ℝ (Measure.dirac (0 : ℝ)))
    exact ha (Filter.Eventually.of_forall (fun _ => rfl))
  · obtain ⟨b, hb⟩ := hK (Kernel.const ℝ (Measure.dirac (0 : ℝ)))
    exact hb (Filter.Eventually.of_forall (fun _ => rfl))
