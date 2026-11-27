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

abbrev Settings (w : World) : Type := Fin w.sA × Fin w.sB

/-- A way of producing the hidden state, for a fixed past: one random state for each
pair of settings, with the law that the world prescribes. Any dependence between
the states for different settings is allowed. -/
structure Mechanism (w : World) (o : ℝ) : Type 1 where
  Ω : Type
  [ms : MeasurableSpace Ω]
  P : Measure Ω
  state : Settings w → Ω → ℝ
  state_meas : ∀ s, Measurable (state s)
  law : ∀ s, Measure.map (state s) P = w.hidden s.1 s.2 o

attribute [instance] Mechanism.ms

/-- A one-bit device choosing the settings from the hidden state. -/
def reader {σ : Type} (q : ℚ) (s s' : σ) (l : ℝ) : σ :=
  if l ≤ (q : ℝ) then s else s'

/-- The state produced under settings `s` makes the device choose `s`. -/
def SelfConsistent {w : World} {o : ℝ} (M : Mechanism w o)
    (g : ℝ → Settings w) (ω : M.Ω) (s : Settings w) : Prop :=
  g (M.state s ω) = s

/-- No self-consistent history exists. -/
def paradox {w : World} {o : ℝ} (M : Mechanism w o) (g : ℝ → Settings w) : Set M.Ω :=
  {ω | ∀ s, ¬ SelfConsistent M g ω s}

/-- At least two self-consistent histories exist. -/
def ambiguous {w : World} {o : ℝ} (M : Mechanism w o) (g : ℝ → Settings w) : Set M.Ω :=
  {ω | ∃ s s', s ≠ s' ∧ SelfConsistent M g ω s ∧ SelfConsistent M g ω s'}

def Result (w : World) : Prop :=
  ∃ s s' : Settings w, s ≠ s' ∧ (s.1 = s'.1 ∨ s.2 = s'.2) ∧
    ∃ (q : ℚ) (δ : ENNReal), 0 < δ ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ 0 < w.past S ∧
        ∀ o ∈ S, Nonempty (Mechanism w o) ∧
          ∀ M : Mechanism w o, ∃ E : Set M.Ω, MeasurableSet E ∧ δ ≤ M.P E ∧
            E ⊆ paradox M (reader q s s') ∧ E ⊆ ambiguous M (reader q s' s)

-- @@ Proof
open MeasureTheory ProbabilityTheory

theorem map_eval_pi {σ : Type} [Fintype σ] (ν : σ → Measure ℝ)
    [∀ s, IsProbabilityMeasure (ν s)] (s : σ) :
    Measure.map (fun x : σ → ℝ => x s) (Measure.pi ν) = ν s := by
  classical
  refine Measure.ext (fun t ht => ?_)
  rw [Measure.map_apply (measurable_pi_apply s) ht]
  have e : (fun x : σ → ℝ => x s) ⁻¹' t
      = Set.univ.pi (fun j => if j = s then t else Set.univ) := by
    ext x
    rw [Set.mem_preimage, Set.mem_pi]
    constructor
    · intro h j _
      by_cases hj : j = s
      · simpa [hj] using h
      · simp [hj]
    · intro h
      have h2 := h s (Set.mem_univ s)
      simpa using h2
  rw [e, Measure.pi_pi, Finset.prod_eq_single s]
  · simp
  · intro j _ hj
    rw [if_neg hj]
    exact measure_univ
  · intro h
    exact absurd (Finset.mem_univ s) h

theorem mech_exists (w : World) (o : ℝ) : Nonempty (Mechanism w o) := by
  haveI : ∀ s : Settings w, IsProbabilityMeasure (w.hidden s.1 s.2 o) := fun s => by
    haveI := w.hidden_markov s.1 s.2
    infer_instance
  exact ⟨{ Ω := Settings w → ℝ
           ms := MeasurableSpace.pi
           P := Measure.pi (fun s : Settings w => w.hidden s.1 s.2 o)
           state := fun s x => x s
           state_meas := fun s => measurable_pi_apply s
           law := fun s => map_eval_pi (fun s : Settings w => w.hidden s.1 s.2 o) s }⟩

theorem gap {P : Measure ℝ} {f g : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g)
    (h : ¬ ∀ᵐ o ∂P, f o ≤ g o) :
    ∃ δ : ENNReal, 0 < δ ∧ ∃ S : Set ℝ, MeasurableSet S ∧ 0 < P S ∧
      ∀ o ∈ S, g o + δ ≤ f o := by
  by_contra hc
  apply h
  have key : ∀ n : ℕ, ∀ᵐ o ∂P, ¬ (g o + (n : ENNReal)⁻¹ ≤ f o) := by
    intro n
    rw [ae_iff]
    have hS : MeasurableSet {o | g o + (n : ENNReal)⁻¹ ≤ f o} :=
      measurableSet_le (hg.add_const _) hf
    have h0 : P {o | g o + (n : ENNReal)⁻¹ ≤ f o} = 0 := by
      by_contra hne
      exact hc ⟨(n : ENNReal)⁻¹, ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n),
        {o | g o + (n : ENNReal)⁻¹ ≤ f o}, hS, pos_iff_ne_zero.2 hne, fun o ho => ho⟩
    simp only [not_not]
    exact h0
  filter_upwards [ae_all_iff.2 key] with o ho
  by_contra hlt
  have hlt' : g o < f o := not_le.1 hlt
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hlt').ne'
  apply ho n
  calc g o + (n : ENNReal)⁻¹ ≤ g o + (f o - g o) := add_le_add le_rfl hn.le
    _ = f o := add_tsub_cancel_of_le hlt'.le

theorem ext_rat (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ q : ℚ, μ (Set.Iic (q : ℝ)) = ν (Set.Iic (q : ℝ))) : μ = ν := by
  refine ext_of_generate_finite (⋃ a : ℚ, {Set.Iic (a : ℝ)}) ?_ ?_ ?_ ?_
  · exact (BorelSpace.measurable_eq (α := ℝ)).trans Real.borel_eq_generateFrom_Iic_rat
  · exact Real.isPiSystem_Iic_rat
  · intro t ht
    rw [Set.mem_iUnion] at ht
    obtain ⟨q, hq⟩ := ht
    rw [Set.mem_singleton_iff] at hq
    rw [hq]
    exact h q
  · rw [measure_univ, measure_univ]

theorem separate (P : Measure ℝ) (K K' : Kernel ℝ ℝ) [IsMarkovKernel K] [IsMarkovKernel K']
    (h : ¬ ∀ᵐ o ∂P, K o = K' o) :
    ∃ q : ℚ,
      (∃ δ : ENNReal, 0 < δ ∧ ∃ S : Set ℝ, MeasurableSet S ∧ 0 < P S ∧
        ∀ o ∈ S, K o (Set.Iic (q : ℝ)) + δ ≤ K' o (Set.Iic (q : ℝ))) ∨
      (∃ δ : ENNReal, 0 < δ ∧ ∃ S : Set ℝ, MeasurableSet S ∧ 0 < P S ∧
        ∀ o ∈ S, K' o (Set.Iic (q : ℝ)) + δ ≤ K o (Set.Iic (q : ℝ))) := by
  by_contra hc
  apply h
  have key : ∀ q : ℚ, ∀ᵐ o ∂P, K o (Set.Iic (q : ℝ)) = K' o (Set.Iic (q : ℝ)) := by
    intro q
    have m : Measurable (fun o => K o (Set.Iic (q : ℝ))) :=
      Kernel.measurable_coe K measurableSet_Iic
    have m' : Measurable (fun o => K' o (Set.Iic (q : ℝ))) :=
      Kernel.measurable_coe K' measurableSet_Iic
    have h1 : ∀ᵐ o ∂P, K o (Set.Iic (q : ℝ)) ≤ K' o (Set.Iic (q : ℝ)) := by
      by_contra hn
      exact hc ⟨q, Or.inr (gap m m' hn)⟩
    have h2 : ∀ᵐ o ∂P, K' o (Set.Iic (q : ℝ)) ≤ K o (Set.Iic (q : ℝ)) := by
      by_contra hn
      exact hc ⟨q, Or.inl (gap m' m hn)⟩
    filter_upwards [h1, h2] with o a b
    exact le_antisymm a b
  filter_upwards [ae_all_iff.2 key] with o ho
  exact ext_rat (K o) (K' o) ho

theorem mech {w : World} {o : ℝ} (M : Mechanism w o) {s s' : Settings w} (hne : s ≠ s')
    {q : ℚ} {δ : ENNReal}
    (hδ : w.hidden s.1 s.2 o (Set.Iic (q : ℝ)) + δ
      ≤ w.hidden s'.1 s'.2 o (Set.Iic (q : ℝ))) :
    ∃ E : Set M.Ω, MeasurableSet E ∧ δ ≤ M.P E ∧
      E ⊆ paradox M (reader q s s') ∧ E ⊆ ambiguous M (reader q s' s) := by
  have hs : ∀ t : Settings w, M.P (M.state t ⁻¹' Set.Iic (q : ℝ))
      = w.hidden t.1 t.2 o (Set.Iic (q : ℝ)) := by
    intro t
    rw [← M.law t, Measure.map_apply (M.state_meas t) measurableSet_Iic]
  have hfin : M.P (M.state s ⁻¹' Set.Iic (q : ℝ)) ≠ ⊤ := by
    rw [hs s]
    haveI := w.hidden_markov s.1 s.2
    exact measure_ne_top _ _
  refine ⟨(M.state s' ⁻¹' Set.Iic (q : ℝ)) \ (M.state s ⁻¹' Set.Iic (q : ℝ)),
    ((M.state_meas s') measurableSet_Iic).diff ((M.state_meas s) measurableSet_Iic),
    ?_, ?_, ?_⟩
  · rw [← hs s, ← hs s'] at hδ
    have hsub : (M.state s' ⁻¹' Set.Iic (q : ℝ)) ⊆
        (M.state s ⁻¹' Set.Iic (q : ℝ)) ∪
          ((M.state s' ⁻¹' Set.Iic (q : ℝ)) \ (M.state s ⁻¹' Set.Iic (q : ℝ))) := by
      intro ω hω
      by_cases c : ω ∈ M.state s ⁻¹' Set.Iic (q : ℝ)
      · exact Or.inl c
      · exact Or.inr ⟨hω, c⟩
    have h2 := hδ.trans ((measure_mono hsub).trans (measure_union_le (μ := M.P) _ _))
    exact (ENNReal.add_le_add_iff_left hfin).1 h2
  · rintro ω ⟨h1, h2⟩
    have h1' : M.state s' ω ≤ (q : ℝ) := h1
    have h2' : ¬ M.state s ω ≤ (q : ℝ) := h2
    show ∀ t, ¬ SelfConsistent M (reader q s s') ω t
    intro t ht
    have ht' : reader q s s' (M.state t ω) = t := ht
    by_cases c : M.state t ω ≤ (q : ℝ)
    · have e : reader q s s' (M.state t ω) = s := if_pos c
      have e2 : t = s := ht'.symm.trans e
      rw [e2] at c
      exact h2' c
    · have e : reader q s s' (M.state t ω) = s' := if_neg c
      have e2 : t = s' := ht'.symm.trans e
      rw [e2] at c
      exact c h1'
  · rintro ω ⟨h1, h2⟩
    have h1' : M.state s' ω ≤ (q : ℝ) := h1
    have h2' : ¬ M.state s ω ≤ (q : ℝ) := h2
    have e1 : reader q s' s (M.state s ω) = s := if_neg h2'
    have e2 : reader q s' s (M.state s' ω) = s' := if_pos h1'
    show ∃ t t', t ≠ t' ∧ SelfConsistent M (reader q s' s) ω t ∧
      SelfConsistent M (reader q s' s) ω t'
    exact ⟨s, s', hne, e1, e2⟩

theorem core (w : World) (s s' : Settings w) (hside : s.1 = s'.1 ∨ s.2 = s'.2)
    (hn : ¬ ∀ᵐ o ∂w.past, w.hidden s.1 s.2 o = w.hidden s'.1 s'.2 o) : Result w := by
  have hne : s ≠ s' := by
    intro e
    subst e
    exact hn (Filter.Eventually.of_forall (fun _ => rfl))
  haveI i1 := w.hidden_markov s.1 s.2
  haveI i2 := w.hidden_markov s'.1 s'.2
  obtain ⟨q, hq⟩ := separate w.past _ _ hn
  rcases hq with ⟨δ, hδ, S, hS, hp, hg⟩ | ⟨δ, hδ, S, hS, hp, hg⟩
  · exact ⟨s, s', hne, hside, q, δ, hδ, S, hS, hp,
      fun o ho => ⟨mech_exists w o, fun M => mech M hne (hg o ho)⟩⟩
  · exact ⟨s', s, hne.symm, hside.imp Eq.symm Eq.symm, q, δ, hδ, S, hS, hp,
      fun o ho => ⟨mech_exists w o, fun M => mech M hne.symm (hg o ho)⟩⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  rcases h with ⟨a, a', b, h⟩ | ⟨a, b, b', h⟩
  · exact core w (a, b) (a', b) (Or.inr rfl) h
  · exact core w (a, b) (a, b') (Or.inl rfl) h

/-- If all settings share one hidden law, the same state can serve for all of them. -/
def constMech (w : World) (o : ℝ) (s : Settings w)
    (hall : ∀ t : Settings w, w.hidden t.1 t.2 o = w.hidden s.1 s.2 o) :
    Mechanism w o where
  Ω := ℝ
  ms := inferInstance
  P := w.hidden s.1 s.2 o
  state := fun _ l => l
  state_meas := fun _ => measurable_id
  law := fun t => Measure.map_id.trans (hall t).symm

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  rintro w ⟨s, s', hne, hside, q, δ, hδ, S, hS, hp, H⟩
  by_contra hn
  have hA : ∀ (a a' : Fin w.sA) (b : Fin w.sB),
      ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a' b o := by
    intro a a' b
    by_contra hc
    exact hn (Or.inl ⟨a, a', b, hc⟩)
  have hB : ∀ (a : Fin w.sA) (b b' : Fin w.sB),
      ∀ᵐ o ∂w.past, w.hidden a b o = w.hidden a b' o := by
    intro a b b'
    by_contra hc
    exact hn (Or.inr ⟨a, b, b', hc⟩)
  have all : ∀ t : Settings w,
      ∀ᵐ o ∂w.past, w.hidden t.1 t.2 o = w.hidden s.1 s.2 o := by
    intro t
    filter_upwards [hA t.1 s.1 t.2, hB s.1 t.2 s.2] with o h1 h2
    exact h1.trans h2
  have all' : ∀ᵐ o ∂w.past, ∀ t : Settings w,
      w.hidden t.1 t.2 o = w.hidden s.1 s.2 o := ae_all_iff.2 all
  have hex : ∃ o, o ∈ S ∧ ∀ t : Settings w,
      w.hidden t.1 t.2 o = w.hidden s.1 s.2 o := by
    by_contra hc
    have hz : w.past S = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 all')
      intro o ho
      rw [Set.mem_setOf_eq]
      intro hall
      exact hc ⟨o, ho, hall⟩
    exact hp.ne' hz
  obtain ⟨o, ho, hall⟩ := hex
  obtain ⟨E, _, hE, hpar, _⟩ := (H o ho).2 (constMech w o s hall)
  have hempty : E = ∅ := by
    apply Set.subset_empty_iff.1
    intro ω hω
    have h1 : ∀ t, ¬ SelfConsistent (constMech w o s hall) (reader q s s') ω t := hpar hω
    exact (h1 (reader q s s' ((constMech w o s hall).state s ω)) rfl).elim
  rw [hempty, measure_empty] at hE
  exact absurd hE (not_le.2 hδ)

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, h⟩ := notAlways
  exact ⟨w, fun r => h (reverse w r)⟩
