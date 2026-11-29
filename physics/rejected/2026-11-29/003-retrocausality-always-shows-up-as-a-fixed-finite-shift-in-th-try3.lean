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
open MeasureTheory

/-- On a set of pasts of nonzero (outer) probability, the hidden state is more likely,
by at least `1/(n+1)`, to lie in the rational interval `(q₁, q₂)` under `Q` than under `P`. -/
def RobustBias (past : Measure ℝ) (P Q : ℝ → Measure ℝ) : Prop :=
  ∃ (q₁ q₂ : ℚ) (n : ℕ),
    ¬ ∀ᵐ o ∂past, ¬ (P o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) + ((n : ENNReal) + 1)⁻¹
        ≤ Q o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)))

/-- Changing one future setting (other setting fixed) shifts the chance of a single
rational-interval event for the hidden state by a definite amount, on non-null pasts. -/
def Result (w : World) : Prop :=
  (∃ (a a' : Fin w.sA) (b : Fin w.sB), RobustBias w.past (w.hidden a b) (w.hidden a' b)) ∨
  (∃ (a : Fin w.sA) (b b' : Fin w.sB), RobustBias w.past (w.hidden a b) (w.hidden a b'))

-- @@ Proof
open MeasureTheory ProbabilityTheory Real

lemma gap {x y : ENNReal} (hlt : x < y) : ∃ n : ℕ, x + ((n : ENNReal) + 1)⁻¹ ≤ y := by
  have hd : y - x ≠ 0 := (tsub_pos_iff_lt.2 hlt).ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hd
  refine ⟨n, ?_⟩
  have h1 : ((n : ENNReal) + 1)⁻¹ ≤ (n : ENNReal)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
  calc x + ((n : ENNReal) + 1)⁻¹ ≤ x + (y - x) := by
        gcongr
        exact h1.trans hn.le
    _ = y := add_tsub_cancel_of_le hlt.le

lemma eq_of_no_gap {x y : ENNReal}
    (h1 : ∀ n : ℕ, ¬ (x + ((n : ENNReal) + 1)⁻¹ ≤ y))
    (h2 : ∀ n : ℕ, ¬ (y + ((n : ENNReal) + 1)⁻¹ ≤ x)) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨n, hn⟩ := gap h
    exact absurd hn (h1 n)
  · exact h
  · obtain ⟨n, hn⟩ := gap h
    exact absurd hn (h2 n)

lemma noBias {x : ENNReal} {n : ℕ} (hx : x ≠ ⊤) :
    ¬ (x + ((n : ENNReal) + 1)⁻¹ ≤ x) := by
  intro h
  have hne : ((n : ENNReal) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
  exact absurd h (not_le.2 (ENNReal.lt_add_right hx hne))

lemma key (P : Measure ℝ) (μ ν : ℝ → Measure ℝ) (hμ : ∀ o, IsFiniteMeasure (μ o))
    (h : ¬ ∀ᵐ o ∂P, μ o = ν o) : RobustBias P μ ν ∨ RobustBias P ν μ := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  apply h
  have A : ∀ q₁ q₂ : ℚ, ∀ n : ℕ, ∀ᵐ o ∂P,
      ¬ (μ o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) + ((n : ENNReal) + 1)⁻¹
        ≤ ν o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ))) := by
    intro q₁ q₂ n
    by_contra hx
    exact h1 ⟨q₁, q₂, n, hx⟩
  have B : ∀ q₁ q₂ : ℚ, ∀ n : ℕ, ∀ᵐ o ∂P,
      ¬ (ν o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) + ((n : ENNReal) + 1)⁻¹
        ≤ μ o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ))) := by
    intro q₁ q₂ n
    by_contra hx
    exact h2 ⟨q₁, q₂, n, hx⟩
  have A' : ∀ᵐ o ∂P, ∀ q₁ q₂ : ℚ, ∀ n : ℕ,
      ¬ (μ o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) + ((n : ENNReal) + 1)⁻¹
        ≤ ν o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ))) :=
    ae_all_iff.2 (fun q₁ => ae_all_iff.2 (fun q₂ => ae_all_iff.2 (fun n => A q₁ q₂ n)))
  have B' : ∀ᵐ o ∂P, ∀ q₁ q₂ : ℚ, ∀ n : ℕ,
      ¬ (ν o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ)) + ((n : ENNReal) + 1)⁻¹
        ≤ μ o (Set.Ioo (q₁ : ℝ) (q₂ : ℝ))) :=
    ae_all_iff.2 (fun q₁ => ae_all_iff.2 (fun q₂ => ae_all_iff.2 (fun n => B q₁ q₂ n)))
  filter_upwards [A', B'] with o hA hB
  haveI := hμ o
  apply measure_ext_Ioo_rat
  intro q₁ q₂
  exact eq_of_no_gap (hA q₁ q₂) (hB q₁ q₂)

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  rcases h with ⟨a, a', b, h⟩ | ⟨a, b, b', h⟩
  · haveI := w.hidden_markov a b
    rcases key w.past (w.hidden a b) (w.hidden a' b) (fun _ => inferInstance) h with h' | h'
    · exact Or.inl ⟨a, a', b, h'⟩
    · exact Or.inl ⟨a', a, b, h'⟩
  · haveI := w.hidden_markov a b
    rcases key w.past (w.hidden a b) (w.hidden a b') (fun _ => inferInstance) h with h' | h'
    · exact Or.inr ⟨a, b, b', h'⟩
    · exact Or.inr ⟨a, b', b, h'⟩

def W0 : World :=
  mkW (fun _ => Kernel.const ℝ (Measure.dirac (0 : ℝ)))
    (fun _ => (inferInstance : IsMarkovKernel (Kernel.const ℝ (Measure.dirac (0 : ℝ)))))

lemma W0_hidden (a : Fin W0.sA) (b : Fin W0.sB) (o : ℝ) :
    W0.hidden a b o = Measure.dirac (0 : ℝ) := rfl

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨W0, ?_⟩
  have hfin : ∀ s : Set ℝ, (Measure.dirac (0 : ℝ)) s ≠ ⊤ := fun s => measure_ne_top _ s
  rintro (⟨a, a', b, q₁, q₂, n, hx⟩ | ⟨a, b, b', q₁, q₂, n, hx⟩)
  · apply hx
    refine Filter.Eventually.of_forall (fun o hle => ?_)
    simp only [W0_hidden] at hle
    exact noBias (hfin _) hle
  · apply hx
    refine Filter.Eventually.of_forall (fun o hle => ?_)
    simp only [W0_hidden] at hle
    exact noBias (hfin _) hle

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w h
  rcases h with ⟨a, a', b, q₁, q₂, n, hx⟩ | ⟨a, b, b', q₁, q₂, n, hx⟩
  · refine Or.inl ⟨a, a', b, ?_⟩
    intro hae
    apply hx
    haveI := w.hidden_markov a' b
    filter_upwards [hae] with o ho hle
    rw [ho] at hle
    exact noBias (measure_ne_top (w.hidden a' b o) _) hle
  · refine Or.inr ⟨a, b, b', ?_⟩
    intro hae
    apply hx
    haveI := w.hidden_markov a b'
    filter_upwards [hae] with o ho hle
    rw [ho] at hle
    exact noBias (measure_ne_top (w.hidden a b' o) _) hle
