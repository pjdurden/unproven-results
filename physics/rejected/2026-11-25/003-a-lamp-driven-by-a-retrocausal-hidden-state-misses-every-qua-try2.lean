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
open scoped ComplexOrder

/-- A bipartite quantum model of arbitrary finite dimensions, with settings `S`, `T`
and outcomes `X`, `Y`. -/
structure QModel (S T X Y : Type) [Fintype X] [Fintype Y] : Type where
  dA : ℕ
  dB : ℕ
  rho : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  rho_pos : rho.PosSemidef
  rho_trace : rho.trace = 1
  E : S → X → Matrix (Fin dA) (Fin dA) ℂ
  F : T → Y → Matrix (Fin dB) (Fin dB) ℂ
  E_pos : ∀ a x, (E a x).PosSemidef
  F_pos : ∀ b y, (F b y).PosSemidef
  E_sum : ∀ a, ∑ x, E a x = 1
  F_sum : ∀ b, ∑ y, F b y = 1

/-- Born probability in a quantum model. -/
def QModel.prob {S T X Y : Type} [Fintype X] [Fintype Y] (Q : QModel S T X Y)
    (a : S) (b : T) (x : X) (y : Y) : ℝ :=
  born Q.rho (Q.E a x) (Q.F b y)

/-- Chance that the lamp is lit (`true`) or dark (`false`), given past and hidden state. -/
def lamp (ε : ENNReal) (D : Set (ℝ × ℝ)) : Bool → ℝ × ℝ → ENNReal
  | true => fun z => D.indicator (fun _ => ε) z
  | false => fun z => 1 - D.indicator (fun _ => ε) z

/-- Probability of outcomes `x`, `y` and lamp state `c` when the settings are `a`, `b`. -/
def stat (w : World) (ε : ENNReal) (D : Set (ℝ × ℝ)) (a : Fin w.sA) (b : Fin w.sB)
    (x : Fin w.kA) (y : Fin w.kB) (c : Bool) : ℝ :=
  (∫⁻ o, ∫⁻ l, w.respond l a b (x, y) * lamp ε D c (o, l) ∂(w.hidden a b o) ∂w.past).toReal

/-- Settings are independent of the past and every pair of settings can occur. -/
def FullyFree (w : World) : Prop :=
  ∃ q : PMF (Fin w.sA × Fin w.sB), (∀ s, q s ≠ 0) ∧ ∀ᵐ o ∂w.past, w.choose o = q

/-- On one of the wings there is a lamp, driven by past and hidden state, that is exactly
quantum at zero efficiency (for free settings), and that misses every quantum model
by at least `δ` times its efficiency. -/
def Result (w : World) : Prop :=
  (∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ ∃ δ : ℝ, 0 < δ ∧
    (FullyFree w →
      ∃ Q : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA) (Fin w.kB × Bool),
        ∀ a b x y c, stat w 0 D a b x y c = Q.prob a b x (y, c)) ∧
    ∀ ε : ENNReal, ε ≤ 1 →
      ∀ Q : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA) (Fin w.kB × Bool),
        ∃ a b x y c, δ * ε.toReal ≤ |stat w ε D a b x y c - Q.prob a b x (y, c)|) ∨
  (∃ D : Set (ℝ × ℝ), MeasurableSet D ∧ ∃ δ : ℝ, 0 < δ ∧
    (FullyFree w →
      ∃ Q : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA × Bool) (Fin w.kB),
        ∀ a b x y c, stat w 0 D a b x y c = Q.prob a b (x, c) y) ∧
    ∀ ε : ENNReal, ε ≤ 1 →
      ∀ Q : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA × Bool) (Fin w.kB),
        ∃ a b x y c, δ * ε.toReal ≤ |stat w ε D a b x y c - Q.prob a b (x, c) y|)

-- @@ Proof
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder

attribute [instance] World.past_prob World.hidden_markov

/-! Linearity of the Born rule -/

theorem born_add_left {m n : Type} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) (F : Matrix n n ℂ) (E E' : Matrix m m ℂ) :
    born ρ (E + E') F = born ρ E F + born ρ E' F := by
  have h : Matrix.kroneckerMap (fun u v : ℂ => u * v) (E + E') F
      = Matrix.kroneckerMap (fun u v : ℂ => u * v) E F
        + Matrix.kroneckerMap (fun u v : ℂ => u * v) E' F := by
    ext i j
    exact add_mul (E i.1 j.1) (E' i.1 j.1) (F i.2 j.2)
  unfold born
  rw [h, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

theorem born_add_right {m n : Type} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) (E : Matrix m m ℂ) (F F' : Matrix n n ℂ) :
    born ρ E (F + F') = born ρ E F + born ρ E F' := by
  have h : Matrix.kroneckerMap (fun u v : ℂ => u * v) E (F + F')
      = Matrix.kroneckerMap (fun u v : ℂ => u * v) E F
        + Matrix.kroneckerMap (fun u v : ℂ => u * v) E F' := by
    ext i j
    exact mul_add (E i.1 j.1) (F i.2 j.2) (F' i.2 j.2)
  unfold born
  rw [h, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

def bornL {m n : Type} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) (F : Matrix n n ℂ) : Matrix m m ℂ →+ ℝ :=
  AddMonoidHom.mk' (fun E => born ρ E F) (born_add_left ρ F)

def bornR {m n : Type} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) (E : Matrix m m ℂ) : Matrix n n ℂ →+ ℝ :=
  AddMonoidHom.mk' (fun F => born ρ E F) (born_add_right ρ E)

theorem born_zero_left {m n : Type} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) (F : Matrix n n ℂ) : born ρ 0 F = 0 :=
  map_zero (bornL ρ F)

theorem born_zero_right {m n : Type} [Fintype m] [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) (E : Matrix m m ℂ) : born ρ E 0 = 0 :=
  map_zero (bornR ρ E)

theorem born_sum_left {m n X : Type} [Fintype m] [Fintype n] [Fintype X]
    (ρ : Matrix (m × n) (m × n) ℂ) (E : X → Matrix m m ℂ) (F : Matrix n n ℂ) :
    ∑ x, born ρ (E x) F = born ρ (∑ x, E x) F :=
  (map_sum (bornL ρ F) E Finset.univ).symm

theorem born_sum_right {m n Y : Type} [Fintype m] [Fintype n] [Fintype Y]
    (ρ : Matrix (m × n) (m × n) ℂ) (E : Matrix m m ℂ) (F : Y → Matrix n n ℂ) :
    ∑ y, born ρ E (F y) = born ρ E (∑ y, F y) :=
  (map_sum (bornR ρ E) F Finset.univ).symm

theorem born_sum {m n X Y : Type} [Fintype m] [Fintype n] [Fintype X] [Fintype Y]
    (ρ : Matrix (m × n) (m × n) ℂ) (E : X → Matrix m m ℂ) (F : Y → Matrix n n ℂ) :
    ∑ p : X × Y, born ρ (E p.1) (F p.2) = born ρ (∑ x, E x) (∑ y, F y) := by
  rw [Fintype.sum_prod_type]
  calc ∑ x, ∑ y, born ρ (E x) (F y)
      = ∑ x, born ρ (E x) (∑ y, F y) :=
        Finset.sum_congr rfl (fun x _ => born_sum_right ρ (E x) F)
    _ = born ρ (∑ x, E x) (∑ y, F y) := born_sum_left ρ E _

theorem born_unit {k n : ℕ} (ρ : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ)
    (h : ρ.trace = 1) : born ρ 1 1 = 1 := by
  have hk : Matrix.kroneckerMap (fun u v : ℂ => u * v)
      (1 : Matrix (Fin k) (Fin k) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    by_cases h1 : i = j <;> by_cases h2 : i' = j' <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]
  unfold born
  rw [hk, Matrix.mul_one, h]
  simp

/-! Measure theory -/

theorem lint_sum {α ι : Type} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z, ∑ i ∈ s, f i z ∂μ = ∑ i ∈ s, ∫⁻ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i), ih]

theorem pmf_sum {α : Type} [Fintype α] (p : PMF α) : ∑ x, p x = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  exact h

/-- Joint law of past and hidden state. -/
def J (w : World) (a : Fin w.sA) (b : Fin w.sB) : Measure (ℝ × ℝ) :=
  Measure.compProd w.past (w.hidden a b)

instance J_prob (w : World) (a : Fin w.sA) (b : Fin w.sB) :
    IsProbabilityMeasure (J w a b) := by
  unfold J
  infer_instance

theorem resp_meas (w : World) (a : Fin w.sA) (b : Fin w.sB) (x : Fin w.kA) (y : Fin w.kB)
    (g : ℝ × ℝ → ENNReal) (hg : Measurable g) :
    Measurable (fun z : ℝ × ℝ => w.respond z.2 a b (x, y) * g z) := by
  have h : Measurable (fun z : ℝ × ℝ => w.respond z.2 a b (x, y)) :=
    (w.respond_meas a b x y).comp measurable_snd
  exact h.mul hg

theorem iter_eq (w : World) (a : Fin w.sA) (b : Fin w.sB) (x : Fin w.kA) (y : Fin w.kB)
    (g : ℝ × ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ o, ∫⁻ l, w.respond l a b (x, y) * g (o, l) ∂(w.hidden a b o) ∂w.past
      = ∫⁻ z, w.respond z.2 a b (x, y) * g z ∂(J w a b) :=
  (Measure.lintegral_compProd (resp_meas w a b x y g hg)).symm

theorem sum_lint (w : World) (a : Fin w.sA) (b : Fin w.sB)
    (g : ℝ × ℝ → ENNReal) (hg : Measurable g) :
    ∑ p : Fin w.kA × Fin w.kB, ∫⁻ z, w.respond z.2 a b (p.1, p.2) * g z ∂(J w a b)
      = ∫⁻ z, g z ∂(J w a b) := by
  have h1 := lint_sum (J w a b) (Finset.univ : Finset (Fin w.kA × Fin w.kB))
    (fun p z => w.respond z.2 a b (p.1, p.2) * g z)
    (fun p => resp_meas w a b p.1 p.2 g hg)
  refine h1.symm.trans ?_
  refine lintegral_congr (fun z => ?_)
  show ∑ p : Fin w.kA × Fin w.kB, w.respond z.2 a b (p.1, p.2) * g z = g z
  rw [← Finset.sum_mul]
  have h : ∑ p : Fin w.kA × Fin w.kB, w.respond z.2 a b (p.1, p.2) = 1 :=
    pmf_sum (w.respond z.2 a b)
  rw [h, one_mul]

theorem lamp_meas (ε : ENNReal) {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (c : Bool) :
    Measurable (lamp ε D c) := by
  have h : Measurable (fun z : ℝ × ℝ => D.indicator (fun _ => ε) z) :=
    measurable_const.indicator hD
  cases c
  · have h2 : Measurable (fun z : ℝ × ℝ => (1 : ENNReal) - D.indicator (fun _ => ε) z) :=
      measurable_const.sub h
    exact h2
  · exact h

theorem lamp_le {ε : ENNReal} (hε : ε ≤ 1) (D : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    lamp ε D true z ≤ 1 := by
  show D.indicator (fun _ => ε) z ≤ 1
  by_cases h : z ∈ D
  · rw [Set.indicator_of_mem h]
    exact hε
  · simp [h]

def cellI (w : World) (ε : ENNReal) (D : Set (ℝ × ℝ)) (a : Fin w.sA) (b : Fin w.sB)
    (p : Fin w.kA × Fin w.kB) : ENNReal :=
  ∫⁻ z, w.respond z.2 a b (p.1, p.2) * lamp ε D true z ∂(J w a b)

theorem cellI_ne_top (w : World) {ε : ENNReal} (hε : ε ≤ 1) (D : Set (ℝ × ℝ))
    (a : Fin w.sA) (b : Fin w.sB) (p : Fin w.kA × Fin w.kB) :
    cellI w ε D a b p ≠ ⊤ := by
  have h : cellI w ε D a b p ≤ ∫⁻ _z, (1 : ENNReal) ∂(J w a b) := by
    unfold cellI
    refine lintegral_mono (fun z => ?_)
    exact (mul_le_mul' (PMF.coe_le_one _ _) (lamp_le hε D z)).trans_eq (one_mul 1)
  have h1 : ∫⁻ _z, (1 : ENNReal) ∂(J w a b) = 1 := by simp
  rw [h1] at h
  exact ne_top_of_le_ne_top ENNReal.one_ne_top h

theorem stat_sum (w : World) {ε : ENNReal} (hε : ε ≤ 1) {D : Set (ℝ × ℝ)}
    (hD : MeasurableSet D) (a : Fin w.sA) (b : Fin w.sB) :
    ∑ p : Fin w.kA × Fin w.kB, stat w ε D a b p.1 p.2 true
      = ε.toReal * (J w a b D).toReal := by
  have hs : ∑ p : Fin w.kA × Fin w.kB, cellI w ε D a b p = ε * J w a b D :=
    (sum_lint w a b (lamp ε D true) (lamp_meas ε hD true)).trans
      (lintegral_indicator_const hD ε)
  calc ∑ p : Fin w.kA × Fin w.kB, stat w ε D a b p.1 p.2 true
      = ∑ p : Fin w.kA × Fin w.kB, (cellI w ε D a b p).toReal :=
        Finset.sum_congr rfl (fun p _ => congrArg ENNReal.toReal
          (iter_eq w a b p.1 p.2 (lamp ε D true) (lamp_meas ε hD true)))
    _ = (∑ p : Fin w.kA × Fin w.kB, cellI w ε D a b p).toReal :=
        (ENNReal.toReal_sum (fun p _ => cellI_ne_top w hε D a b p)).symm
    _ = ε.toReal * (J w a b D).toReal := by rw [hs, ENNReal.toReal_mul]

theorem exists_D {μ ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ≠ ν) : ∃ D, MeasurableSet D ∧ (μ D).toReal ≠ (ν D).toReal := by
  by_contra hc
  apply h
  refine Measure.ext (fun D hD => ?_)
  have e : (μ D).toReal = (ν D).toReal := by
    by_contra hne
    exact hc ⟨D, hD, hne⟩
  calc μ D = ENNReal.ofReal (μ D).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ D)).symm
    _ = ENNReal.ofReal (ν D).toReal := by rw [e]
    _ = ν D := ENNReal.ofReal_toReal (measure_ne_top ν D)

theorem ae_of_J (w : World) (a a' : Fin w.sA) (b b' : Fin w.sB)
    (h : J w a b = J w a' b') :
    ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b' o := by
  have h' : Measure.compProd w.past (w.hidden a b)
      = Measure.compProd w.past (w.hidden a' b') := h
  exact Kernel.ae_eq_of_compProd_eq h'

/-! The gap -/

theorem sum_err {P : Type} [Fintype P] (u v : P → ℝ) (c : ℝ)
    (h : ∀ p, |u p - v p| < c) :
    |∑ p, u p - ∑ p, v p| ≤ (Fintype.card P : ℝ) * c := by
  calc |∑ p, u p - ∑ p, v p| = |∑ p, (u p - v p)| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ p, |u p - v p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : P, c := Finset.sum_le_sum (fun p _ => (h p).le)
    _ = (Fintype.card P : ℝ) * c := by simp

theorem gap_core {P : Type} [Fintype P] (p0 : P) (u u' v v' : P → ℝ) (e r r' δ : ℝ)
    (he : 0 ≤ e) (hδ : δ = |r - r'| / (2 * (Fintype.card P : ℝ) + 1))
    (hu : ∑ p, u p = e * r) (hu' : ∑ p, u' p = e * r')
    (hv : ∑ p, v p = ∑ p, v' p) :
    (∃ p, δ * e ≤ |u p - v p|) ∨ (∃ p, δ * e ≤ |u' p - v' p|) := by
  by_contra h
  have h1 : ∀ p, |u p - v p| < δ * e := by
    intro p
    by_contra hp
    exact h (Or.inl ⟨p, not_lt.mp hp⟩)
  have h2 : ∀ p, |u' p - v' p| < δ * e := by
    intro p
    by_contra hp
    exact h (Or.inr ⟨p, not_lt.mp hp⟩)
  have b1 := sum_err u v _ h1
  have b2 := sum_err u' v' _ h2
  rw [hu] at b1
  rw [hu', ← hv] at b2
  obtain ⟨c1, c2⟩ := abs_le.mp b1
  obtain ⟨c3, c4⟩ := abs_le.mp b2
  have hpos : 0 < δ * e := lt_of_le_of_lt (abs_nonneg _) (h1 p0)
  have hN : (2 * (Fintype.card P : ℝ) + 1) ≠ 0 := by positivity
  have hr : |r - r'| = δ * (2 * (Fintype.card P : ℝ) + 1) := by
    rw [hδ, div_mul_cancel₀ _ hN]
  have h3 : |e * r - e * r'| ≤ 2 * ((Fintype.card P : ℝ) * (δ * e)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : |e * r - e * r'| = e * |r - r'| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg he]
  rw [h4, hr] at h3
  have h5 : e * (δ * (2 * (Fintype.card P : ℝ) + 1))
      = 2 * ((Fintype.card P : ℝ) * (δ * e)) + δ * e := by ring
  linarith

/-! Zero efficiency -/

theorem cell_free (w : World) (hf : FullyFree w) (a : Fin w.sA) (b : Fin w.sB)
    (x : Fin w.kA) (y : Fin w.kB) :
    ∫⁻ o, ∫⁻ l, w.respond l a b (x, y) ∂(w.hidden a b o) ∂w.past
      = ENNReal.ofReal (born w.rho (w.effA a x) (w.effB b y)) := by
  obtain ⟨q, hq, hae⟩ := hf
  have h := w.agrees a b x y
  have h1 : ∫⁻ o, w.choose o (a, b) * ∫⁻ l, w.respond l a b (x, y) ∂(w.hidden a b o) ∂w.past
      = ∫⁻ o, q (a, b) * ∫⁻ l, w.respond l a b (x, y) ∂(w.hidden a b o) ∂w.past :=
    lintegral_congr_ae (hae.mono (fun o ho => by simp only [ho]))
  have h2 : ∫⁻ o, w.choose o (a, b) ∂w.past = q (a, b) := by
    have h2' : ∫⁻ o, w.choose o (a, b) ∂w.past = ∫⁻ _o, q (a, b) ∂w.past :=
      lintegral_congr_ae (hae.mono (fun o ho => by simp only [ho]))
    rw [h2', lintegral_const, measure_univ, mul_one]
  have ht : q (a, b) ≠ ⊤ := q.apply_ne_top (a, b)
  rw [h1, lintegral_const_mul' _ _ ht, h2] at h
  have h3 := congrArg (fun t => (q (a, b))⁻¹ * t) h
  simp only [← mul_assoc, ENNReal.inv_mul_cancel (hq (a, b)) ht, one_mul] at h3
  exact h3

theorem sum_cells (w : World) (a : Fin w.sA) (b : Fin w.sB) :
    ∑ p : Fin w.kA × Fin w.kB,
      ∫⁻ o, ∫⁻ l, w.respond l a b (p.1, p.2) ∂(w.hidden a b o) ∂w.past = 1 := by
  have h := sum_lint w a b (fun _ => 1) measurable_const
  have h1 : ∫⁻ _z : ℝ × ℝ, (1 : ENNReal) ∂(J w a b) = 1 := by simp
  rw [h1] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have h2 := iter_eq w a b p.1 p.2 (fun _ => 1) measurable_const
  rw [← h2]
  simp only [mul_one]

theorem nn {P : Type} [Fintype P] (f : P → ℝ) (h : ∑ p, f p = 1)
    (h' : ∑ p, ENNReal.ofReal (f p) = 1) (p : P) :
    (ENNReal.ofReal (f p)).toReal = f p := by
  have h2 := congrArg ENNReal.toReal h'
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at h2
  have h3 : ∑ p, (ENNReal.ofReal (f p)).toReal = 1 := by simpa using h2
  have hle : ∀ i ∈ (Finset.univ : Finset P), f i ≤ (ENNReal.ofReal (f i)).toReal := by
    intro i _
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  have h4 := (Finset.sum_eq_sum_iff_of_le hle).mp (h.trans h3.symm)
  exact (h4 p (Finset.mem_univ p)).symm

theorem cell_real (w : World) (hf : FullyFree w) (a : Fin w.sA) (b : Fin w.sB)
    (x : Fin w.kA) (y : Fin w.kB) :
    (∫⁻ o, ∫⁻ l, w.respond l a b (x, y) ∂(w.hidden a b o) ∂w.past).toReal
      = born w.rho (w.effA a x) (w.effB b y) := by
  rw [cell_free w hf a b x y]
  have h1 : ∑ p : Fin w.kA × Fin w.kB, born w.rho (w.effA a p.1) (w.effB b p.2) = 1 := by
    have h := born_sum w.rho (w.effA a) (w.effB b)
    rw [w.effA_sum a, w.effB_sum b, born_unit w.rho w.rho_trace] at h
    exact h
  have h2 : ∑ p : Fin w.kA × Fin w.kB,
      ENNReal.ofReal (born w.rho (w.effA a p.1) (w.effB b p.2)) = 1 := by
    rw [← sum_cells w a b]
    exact Finset.sum_congr rfl (fun p _ => (cell_free w hf a b p.1 p.2).symm)
  exact nn (fun p : Fin w.kA × Fin w.kB => born w.rho (w.effA a p.1) (w.effB b p.2))
    h1 h2 (x, y)

theorem lamp_zero_true (D : Set (ℝ × ℝ)) (z : ℝ × ℝ) : lamp 0 D true z = 0 := by
  show D.indicator (fun _ => (0 : ENNReal)) z = 0
  by_cases h : z ∈ D <;> simp [h]

theorem lamp_zero_false (D : Set (ℝ × ℝ)) (z : ℝ × ℝ) : lamp 0 D false z = 1 := by
  have h : D.indicator (fun _ => (0 : ENNReal)) z = 0 := lamp_zero_true D z
  show 1 - D.indicator (fun _ => (0 : ENNReal)) z = 1
  rw [h, tsub_zero]

theorem stat_zero_true (w : World) (D : Set (ℝ × ℝ)) (a : Fin w.sA) (b : Fin w.sB)
    (x : Fin w.kA) (y : Fin w.kB) : stat w 0 D a b x y true = 0 := by
  unfold stat
  simp [lamp_zero_true]

theorem stat_zero_false (w : World) (hf : FullyFree w) (D : Set (ℝ × ℝ))
    (a : Fin w.sA) (b : Fin w.sB) (x : Fin w.kA) (y : Fin w.kB) :
    stat w 0 D a b x y false = born w.rho (w.effA a x) (w.effB b y) := by
  rw [← cell_real w hf a b x y]
  unfold stat
  simp only [lamp_zero_false, mul_one]

def bit {d : ℕ} : Bool → Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ
  | true, _ => 0
  | false, M => M

def zeroB (w : World) : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA) (Fin w.kB × Bool) where
  dA := w.dA
  dB := w.dB
  rho := w.rho
  rho_pos := w.rho_pos
  rho_trace := w.rho_trace
  E := w.effA
  F := fun b p => bit p.2 (w.effB b p.1)
  E_pos := w.effA_pos
  F_pos := by
    rintro b ⟨y, _ | _⟩
    · exact w.effB_pos b y
    · exact Matrix.PosSemidef.zero
  E_sum := w.effA_sum
  F_sum := by
    intro b
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simpa [bit] using w.effB_sum b

def zeroA (w : World) : QModel (Fin w.sA) (Fin w.sB) (Fin w.kA × Bool) (Fin w.kB) where
  dA := w.dA
  dB := w.dB
  rho := w.rho
  rho_pos := w.rho_pos
  rho_trace := w.rho_trace
  E := fun a p => bit p.2 (w.effA a p.1)
  F := w.effB
  E_pos := by
    rintro a ⟨x, _ | _⟩
    · exact w.effA_pos a x
    · exact Matrix.PosSemidef.zero
  F_pos := w.effB_pos
  E_sum := by
    intro a
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simpa [bit] using w.effA_sum a
  F_sum := w.effB_sum

theorem zero_statB (w : World) (hf : FullyFree w) (D : Set (ℝ × ℝ))
    (a : Fin w.sA) (b : Fin w.sB) (x : Fin w.kA) (y : Fin w.kB) (c : Bool) :
    stat w 0 D a b x y c = (zeroB w).prob a b x (y, c) := by
  cases c
  · exact stat_zero_false w hf D a b x y
  · exact (stat_zero_true w D a b x y).trans (born_zero_right w.rho (w.effA a x)).symm

theorem zero_statA (w : World) (hf : FullyFree w) (D : Set (ℝ × ℝ))
    (a : Fin w.sA) (b : Fin w.sB) (x : Fin w.kA) (y : Fin w.kB) (c : Bool) :
    stat w 0 D a b x y c = (zeroA w).prob a b (x, c) y := by
  cases c
  · exact stat_zero_false w hf D a b x y
  · exact (stat_zero_true w D a b x y).trans (born_zero_left w.rho (w.effB b y)).symm

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w (⟨a, a', b, h⟩ | ⟨a, b, b', h⟩)
  · have hJ : J w a b ≠ J w a' b := fun e => h (ae_of_J w a a' b b e)
    obtain ⟨D, hD, hne⟩ := exists_D hJ
    refine Or.inl ⟨D, hD, |(J w a b D).toReal - (J w a' b D).toReal|
      / (2 * (Fintype.card (Fin w.kA × Fin w.kB) : ℝ) + 1), ?_, ?_, ?_⟩
    · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)
    · intro hf
      exact ⟨zeroB w, fun a b x y c => zero_statB w hf D a b x y c⟩
    · intro ε hε Q
      have hv : ∑ p : Fin w.kA × Fin w.kB, Q.prob a b p.1 (p.2, true)
          = ∑ p : Fin w.kA × Fin w.kB, Q.prob a' b p.1 (p.2, true) := by
        have h1 := born_sum Q.rho (Q.E a) (fun y => Q.F b (y, true))
        have h2 := born_sum Q.rho (Q.E a') (fun y => Q.F b (y, true))
        rw [Q.E_sum a] at h1
        rw [Q.E_sum a'] at h2
        exact h1.trans h2.symm
      rcases gap_core ((w.respond 0 a b).support_nonempty.some)
        (fun p : Fin w.kA × Fin w.kB => stat w ε D a b p.1 p.2 true)
        (fun p => stat w ε D a' b p.1 p.2 true)
        (fun p => Q.prob a b p.1 (p.2, true))
        (fun p => Q.prob a' b p.1 (p.2, true))
        ε.toReal (J w a b D).toReal (J w a' b D).toReal _
        ENNReal.toReal_nonneg rfl (stat_sum w hε hD a b) (stat_sum w hε hD a' b) hv
        with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact ⟨a, b, p.1, p.2, true, hp⟩
      · exact ⟨a', b, p.1, p.2, true, hp⟩
  · have hJ : J w a b ≠ J w a b' := fun e => h (ae_of_J w a a b b' e)
    obtain ⟨D, hD, hne⟩ := exists_D hJ
    refine Or.inr ⟨D, hD, |(J w a b D).toReal - (J w a b' D).toReal|
      / (2 * (Fintype.card (Fin w.kA × Fin w.kB) : ℝ) + 1), ?_, ?_, ?_⟩
    · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)
    · intro hf
      exact ⟨zeroA w, fun a b x y c => zero_statA w hf D a b x y c⟩
    · intro ε hε Q
      have hv : ∑ p : Fin w.kA × Fin w.kB, Q.prob a b (p.1, true) p.2
          = ∑ p : Fin w.kA × Fin w.kB, Q.prob a b' (p.1, true) p.2 := by
        have h1 := born_sum Q.rho (fun x => Q.E a (x, true)) (Q.F b)
        have h2 := born_sum Q.rho (fun x => Q.E a (x, true)) (Q.F b')
        rw [Q.F_sum b] at h1
        rw [Q.F_sum b'] at h2
        exact h1.trans h2.symm
      rcases gap_core ((w.respond 0 a b).support_nonempty.some)
        (fun p : Fin w.kA × Fin w.kB => stat w ε D a b p.1 p.2 true)
        (fun p => stat w ε D a b' p.1 p.2 true)
        (fun p => Q.prob a b (p.1, true) p.2)
        (fun p => Q.prob a b' (p.1, true) p.2)
        ε.toReal (J w a b D).toReal (J w a b' D).toReal _
        ENNReal.toReal_nonneg rfl (stat_sum w hε hD a b) (stat_sum w hε hD a b') hv
        with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact ⟨a, b, p.1, p.2, true, hp⟩
      · exact ⟨a, b', p.1, p.2, true, hp⟩

/-! A world where the result fails -/

def W0 : World :=
  mkW (fun _ => Kernel.const ℝ (Measure.dirac (0 : ℝ)))
    (fun _ => (inferInstance : IsMarkovKernel (Kernel.const ℝ (Measure.dirac (0 : ℝ)))))

theorem lamp_one (D : Set (ℝ × ℝ)) (d : Bool)
    (hd : d = true ↔ ((0 : ℝ), (0 : ℝ)) ∈ D) (c : Bool) :
    lamp 1 D c ((0 : ℝ), (0 : ℝ)) = if c = d then 1 else 0 := by
  by_cases hz : ((0 : ℝ), (0 : ℝ)) ∈ D
  · have e : d = true := hd.mpr hz
    have hi : D.indicator (fun _ => (1 : ENNReal)) ((0 : ℝ), (0 : ℝ)) = 1 :=
      Set.indicator_of_mem hz _
    rw [e]
    cases c
    · change 1 - D.indicator (fun _ => (1 : ENNReal)) ((0 : ℝ), (0 : ℝ)) = _
      rw [hi]
      simp
    · change D.indicator (fun _ => (1 : ENNReal)) ((0 : ℝ), (0 : ℝ)) = _
      rw [hi]
      simp
  · have e : d = false := by
      cases d
      · rfl
      · exact absurd (hd.mp rfl) hz
    have hi : D.indicator (fun _ => (1 : ENNReal)) ((0 : ℝ), (0 : ℝ)) = 0 := by
      classical
      rw [Set.indicator_apply, if_neg hz]
    rw [e]
    cases c
    · change 1 - D.indicator (fun _ => (1 : ENNReal)) ((0 : ℝ), (0 : ℝ)) = _
      rw [hi]
      simp
    · change D.indicator (fun _ => (1 : ENNReal)) ((0 : ℝ), (0 : ℝ)) = _
      rw [hi]
      simp

theorem W0_stat (D : Set (ℝ × ℝ)) (d : Bool)
    (hd : d = true ↔ ((0 : ℝ), (0 : ℝ)) ∈ D)
    (a : Fin 2) (b x y : Fin 1) (c : Bool) :
    stat W0 1 D a b x y c = if c = d then (1 : ℝ) else 0 := by
  obtain rfl : x = 0 := Subsingleton.elim _ _
  obtain rfl : y = 0 := Subsingleton.elim _ _
  have h : stat W0 1 D a b (0 : Fin 1) (0 : Fin 1) c
      = (∫⁻ o, ∫⁻ l, (PMF.pure ((0 : Fin 1), (0 : Fin 1)) : PMF (Fin 1 × Fin 1))
            ((0 : Fin 1), (0 : Fin 1)) * lamp 1 D c (o, l)
          ∂(Measure.dirac (0 : ℝ)) ∂(Measure.dirac (0 : ℝ))).toReal := rfl
  have hp : (PMF.pure ((0 : Fin 1), (0 : Fin 1)) : PMF (Fin 1 × Fin 1))
      ((0 : Fin 1), (0 : Fin 1)) = 1 := by
    simp [PMF.pure_apply]
  rw [hp] at h
  refine h.trans ?_
  rw [lintegral_dirac, lintegral_dirac, lamp_one D d hd c, one_mul]
  split_ifs <;> simp

def toyB (d : Bool) : QModel (Fin 2) (Fin 1) (Fin 1) (Fin 1 × Bool) where
  dA := 1
  dB := 1
  rho := 1
  rho_pos := Matrix.PosSemidef.one
  rho_trace := by simp
  E := fun _ _ => 1
  F := fun _ p => if p.2 = d then 1 else 0
  E_pos := fun _ _ => Matrix.PosSemidef.one
  F_pos := by
    intro b p
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  E_sum := by intro a; simp
  F_sum := by
    intro b
    rw [Fintype.sum_prod_type]
    cases d <;> simp only [Fintype.sum_bool] <;> simp

def toyA (d : Bool) : QModel (Fin 2) (Fin 1) (Fin 1 × Bool) (Fin 1) where
  dA := 1
  dB := 1
  rho := 1
  rho_pos := Matrix.PosSemidef.one
  rho_trace := by simp
  E := fun _ p => if p.2 = d then 1 else 0
  F := fun _ _ => 1
  E_pos := by
    intro b p
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  F_pos := fun _ _ => Matrix.PosSemidef.one
  E_sum := by
    intro b
    rw [Fintype.sum_prod_type]
    cases d <;> simp only [Fintype.sum_bool] <;> simp
  F_sum := by intro a; simp

theorem toyB_prob (d : Bool) (a : Fin 2) (b x y : Fin 1) (c : Bool) :
    (toyB d).prob a b x (y, c) = if c = d then (1 : ℝ) else 0 := by
  change born (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) 1
    (if c = d then 1 else 0) = _
  split_ifs
  · exact born_one
  · exact born_zero_right _ _

theorem toyA_prob (d : Bool) (a : Fin 2) (b x y : Fin 1) (c : Bool) :
    (toyA d).prob a b (x, c) y = if c = d then (1 : ℝ) else 0 := by
  change born (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
    (if c = d then 1 else 0) 1 = _
  split_ifs
  · exact born_one
  · exact born_zero_left _ _

theorem exists_bit (D : Set (ℝ × ℝ)) :
    ∃ d : Bool, (d = true ↔ ((0 : ℝ), (0 : ℝ)) ∈ D) := by
  by_cases hz : ((0 : ℝ), (0 : ℝ)) ∈ D
  · exact ⟨true, fun _ => hz, fun _ => rfl⟩
  · exact ⟨false, fun h => absurd h (by decide), fun h => absurd h hz⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨W0, ?_⟩
  rintro (⟨D, _, δ, hδ, _, h⟩ | ⟨D, _, δ, hδ, _, h⟩)
  · obtain ⟨d, hd⟩ := exists_bit D
    obtain ⟨a, b, x, y, c, hh⟩ := h 1 le_rfl (toyB d)
    have key : stat W0 1 D a b x y c - (toyB d).prob a b x (y, c) = 0 :=
      sub_eq_zero.mpr ((W0_stat D d hd a b x y c).trans (toyB_prob d a b x y c).symm)
    have hh2 : δ * (1 : ENNReal).toReal ≤ |(0 : ℝ)| :=
      le_trans hh (le_of_eq (congrArg (fun t : ℝ => |t|) key))
    have hh3 : δ ≤ 0 := by simpa using hh2
    linarith
  · obtain ⟨d, hd⟩ := exists_bit D
    obtain ⟨a, b, x, y, c, hh⟩ := h 1 le_rfl (toyA d)
    have key : stat W0 1 D a b x y c - (toyA d).prob a b (x, c) y = 0 :=
      sub_eq_zero.mpr ((W0_stat D d hd a b x y c).trans (toyA_prob d a b x y c).symm)
    have hh2 : δ * (1 : ENNReal).toReal ≤ |(0 : ℝ)| :=
      le_trans hh (le_of_eq (congrArg (fun t : ℝ => |t|) key))
    have hh3 : δ ≤ 0 := by simpa using hh2
    linarith
