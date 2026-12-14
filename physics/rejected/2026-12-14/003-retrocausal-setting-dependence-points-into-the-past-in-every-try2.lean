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

/-- Time coordinate of event `e` in the inertial frame moving with velocity
`(vx, vy, vz)` (units with c = 1). -/
def boostedTime (vx vy vz : ℝ) (e : Event) : ℝ :=
  (e.t - (vx * e.x + vy * e.y + vz * e.z)) / Real.sqrt (1 - (vx ^ 2 + vy ^ 2 + vz ^ 2))

/-- Changing the setting on wing A, with B's setting fixed, changes the hidden law
on a non-null set of pasts. -/
def SettingAShiftsHidden (w : World) : Prop :=
  ∃ (a a' : Fin w.sA) (b : Fin w.sB), ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o

/-- Changing the setting on wing B, with A's setting fixed, changes the hidden law
on a non-null set of pasts. -/
def SettingBShiftsHidden (w : World) : Prop :=
  ∃ (a : Fin w.sA) (b b' : Fin w.sB), ¬ ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o

/-- In every subluminal inertial frame, some wing's setting changes the hidden law
and that wing's measurement happens strictly later than the hidden state. -/
def Result (w : World) : Prop :=
  ∀ vx vy vz : ℝ, vx ^ 2 + vy ^ 2 + vz ^ 2 < 1 →
    (SettingAShiftsHidden w ∧
        boostedTime vx vy vz w.hiddenAt < boostedTime vx vy vz w.measA) ∨
    (SettingBShiftsHidden w ∧
        boostedTime vx vy vz w.hiddenAt < boostedTime vx vy vz w.measB)

-- @@ Proof
open MeasureTheory ProbabilityTheory

lemma precedes_boosted (p q : Event) (h : Precedes p q) (vx vy vz : ℝ)
    (hv : vx ^ 2 + vy ^ 2 + vz ^ 2 < 1) :
    boostedTime vx vy vz p < boostedTime vx vy vz q := by
  obtain ⟨ht, hc⟩ := h
  unfold boostedTime
  have hs : 0 < Real.sqrt (1 - (vx ^ 2 + vy ^ 2 + vz ^ 2)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hD : 0 < q.t - p.t := sub_pos.mpr ht
  have cs : (vx * (q.x - p.x) + vy * (q.y - p.y) + vz * (q.z - p.z)) ^ 2 ≤
      (vx ^ 2 + vy ^ 2 + vz ^ 2) *
        ((q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 + (q.z - p.z) ^ 2) := by
    nlinarith [sq_nonneg (vx * (q.y - p.y) - vy * (q.x - p.x)),
      sq_nonneg (vx * (q.z - p.z) - vz * (q.x - p.x)),
      sq_nonneg (vy * (q.z - p.z) - vz * (q.y - p.y))]
  have hn : 0 ≤ vx ^ 2 + vy ^ 2 + vz ^ 2 := by positivity
  have h2 : (vx ^ 2 + vy ^ 2 + vz ^ 2) *
        ((q.x - p.x) ^ 2 + (q.y - p.y) ^ 2 + (q.z - p.z) ^ 2) ≤
      (vx ^ 2 + vy ^ 2 + vz ^ 2) * (q.t - p.t) ^ 2 :=
    mul_le_mul_of_nonneg_left hc hn
  have h4 : (vx ^ 2 + vy ^ 2 + vz ^ 2) * (q.t - p.t) ^ 2 < (q.t - p.t) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hv) (pow_pos hD 2)]
  have h3 : vx * (q.x - p.x) + vy * (q.y - p.y) + vz * (q.z - p.z) < q.t - p.t := by
    by_contra hh
    push_neg at hh
    nlinarith [mul_le_mul hh hh hD.le (hD.le.trans hh), cs, h2, h4]
  have e : (q.t - (vx * q.x + vy * q.y + vz * q.z)) - (p.t - (vx * p.x + vy * p.y + vz * p.z))
      = (q.t - p.t) - (vx * (q.x - p.x) + vy * (q.y - p.y) + vz * (q.z - p.z)) := by ring
  have hlt : p.t - (vx * p.x + vy * p.y + vz * p.z) < q.t - (vx * q.x + vy * q.y + vz * q.z) := by
    linarith
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hlt (inv_pos.mpr hs)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h vx vy vz hv
  rcases h with hA | hB
  · exact Or.inl ⟨hA, precedes_boosted _ _ w.hidden_before_A vx vy vz hv⟩
  · exact Or.inr ⟨hB, precedes_boosted _ _ w.hidden_before_B vx vy vz hv⟩

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  refine ⟨w, fun hR => hw ?_⟩
  rcases hR 0 0 0 (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h
