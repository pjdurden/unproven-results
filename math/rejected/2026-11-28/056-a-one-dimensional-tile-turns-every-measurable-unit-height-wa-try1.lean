-- @@ Hyp
open MeasureTheory

/-- The exponential character `x ↦ exp(2πi ⟨l, x⟩)` on `ℝ^d` (modelled as `Fin d → ℝ`
with Lebesgue measure). -/
def expChar {d : ℕ} (l x : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((∑ i, l i * x i : ℝ)) : ℂ))

/-- `Ω` is spectral: there is a frequency set `Λ` such that the exponentials
`{e_l | l ∈ Λ}` restricted to `Ω` form an orthogonal basis of `L²(Ω)`. In other words,
they are pairwise orthogonal in `L²(Ω)`, and only the zero function (a.e.) in `L²(Ω)` is
orthogonal to all of them. -/
def IsSpectral {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop :=
  ∃ Λ : Set (Fin d → ℝ),
    (∀ l ∈ Λ, ∀ m ∈ Λ, l ≠ m →
      ∫ x in Ω, expChar l x * starRingEnd ℂ (expChar m x) = 0) ∧
    (∀ f : (Fin d → ℝ) → ℂ, MemLp f 2 (volume.restrict Ω) →
      (∀ l ∈ Λ, ∫ x in Ω, f x * starRingEnd ℂ (expChar l x) = 0) →
      f =ᵐ[volume.restrict Ω] 0)

/-- `Ω` tiles `ℝ^d` by translations: there is a translation set `T` with
`∑_{t ∈ T} 1_Ω(x - t) = 1` for almost every `x`. -/
def IsTranslationalTile {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop :=
  ∃ T : Set (Fin d → ℝ),
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      (∑' t : T, Ω.indicator (fun _ => (1 : ENNReal)) (x - (t : Fin d → ℝ))) = 1

/-- Fuglede's conjecture in dimensions 1 and 2: a measurable set of finite positive
Lebesgue measure in `ℝ` or `ℝ²` is spectral if and only if it tiles by translations. -/
def Hypothesis : Prop :=
  ∀ d : ℕ, (d = 1 ∨ d = 2) →
    ∀ Ω : Set (Fin d → ℝ), MeasurableSet Ω →
      0 < volume Ω → volume Ω < ⊤ →
        (IsSpectral Ω ↔ IsTranslationalTile Ω)

-- @@ Stmt
open MeasureTheory

/-- The unit-height strip over `Ω ⊂ ℝ` with measurable "floor" `φ`, as a subset of `ℝ²`. -/
def strip (Ω : Set ℝ) (φ : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Ω ∧ φ (p 0) ≤ p 1 ∧ p 1 < φ (p 0) + 1}

def Result : Prop :=
  ∀ (Ω : Set ℝ) (φ : ℝ → ℝ), MeasurableSet Ω → Measurable φ →
    0 < volume Ω → volume Ω < ⊤ →
    (∃ T : Set ℝ, ∀ᵐ x ∂(volume : Measure ℝ),
        (∑' t : T, Ω.indicator (fun _ => (1 : ENNReal)) (x - (t : ℝ))) = 1) →
    IsSpectral (strip Ω φ)

-- @@ Proof
open MeasureTheory

def stripProd (Ω : Set ℝ) (φ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ω ∧ φ q.1 ≤ q.2 ∧ q.2 < φ q.1 + 1}

def stripLattice (T : Set ℝ) : Set (Fin 2 → ℝ) :=
  {q | q 0 ∈ T ∧ ∃ k : ℤ, q 1 = k}

lemma ind_pos {α : Type*} {s : Set α} {a : α} (h : a ∈ s) (f : α → ENNReal) :
    s.indicator f a = f a :=
  Set.indicator_of_mem h f

lemma ind_neg {α : Type*} {s : Set α} {a : α} (h : a ∉ s) (f : α → ENNReal) :
    s.indicator f a = 0 := by
  first
  | exact Set.indicator_of_notMem h f
  | exact Set.indicator_of_not_mem h f
  | simp [Set.indicator, h]

lemma floor_key (y c b : ℝ) :
    ((∃ k : ℤ, b = k) ∧ c ≤ y - b ∧ y - b < c + 1) ↔ b = ((⌊y - c⌋ : ℤ) : ℝ) := by
  constructor
  · rintro ⟨⟨k, rfl⟩, h1, h2⟩
    have hk : ⌊y - c⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    rw [hk]
  · rintro rfl
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · have := Int.floor_le (y - c)
      linarith
    · have := Int.lt_floor_add_one (y - c)
      linarith

lemma stripProd_meas (Ω : Set ℝ) (φ : ℝ → ℝ) (hΩ : MeasurableSet Ω) (hφ : Measurable φ) :
    MeasurableSet (stripProd Ω φ) := by
  have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ω} := hΩ.preimage measurable_fst
  have h2 : MeasurableSet {q : ℝ × ℝ | φ q.1 ≤ q.2} :=
    measurableSet_le (hφ.comp measurable_fst) measurable_snd
  have h3 : MeasurableSet {q : ℝ × ℝ | q.2 < φ q.1 + 1} :=
    measurableSet_lt measurable_snd ((hφ.comp measurable_fst).add_const 1)
  have e : stripProd Ω φ
      = {q : ℝ × ℝ | q.1 ∈ Ω} ∩ ({q : ℝ × ℝ | φ q.1 ≤ q.2} ∩ {q : ℝ × ℝ | q.2 < φ q.1 + 1}) := by
    ext q
    simp [stripProd]
  rw [e]
  exact h1.inter (h2.inter h3)

lemma strip_eq (Ω : Set ℝ) (φ : ℝ → ℝ) :
    strip Ω φ = (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹' stripProd Ω φ := by
  ext p
  first
  | exact Iff.rfl
  | simp [strip, stripProd, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo,
      piFinTwoEquiv]

lemma strip_meas (Ω : Set ℝ) (φ : ℝ → ℝ) (hΩ : MeasurableSet Ω) (hφ : Measurable φ) :
    MeasurableSet (strip Ω φ) := by
  rw [strip_eq]
  exact (stripProd_meas Ω φ hΩ hφ).preimage MeasurableEquiv.finTwoArrow.measurable

lemma slice_vol (Ω : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    volume (Prod.mk x ⁻¹' stripProd Ω φ) = Ω.indicator (fun _ => (1 : ENNReal)) x := by
  by_cases hx : x ∈ Ω
  · have e : Prod.mk x ⁻¹' stripProd Ω φ = Set.Ico (φ x) (φ x + 1) := by
      ext y
      simp [stripProd, hx]
    rw [e, Real.volume_Ico, ind_pos hx]
    simp
  · have e : Prod.mk x ⁻¹' stripProd Ω φ = ∅ := by
      ext y
      simp [stripProd, hx]
    rw [e, measure_empty, ind_neg hx]

lemma vol_strip (Ω : Set ℝ) (φ : ℝ → ℝ) (hΩ : MeasurableSet Ω) (hφ : Measurable φ) :
    volume (strip Ω φ) = volume Ω := by
  rw [strip_eq, (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_apply (stripProd_meas Ω φ hΩ hφ)]
  rw [lintegral_congr (fun x => slice_vol Ω φ x)]
  first
  | rw [lintegral_indicator_const hΩ, one_mul]
  | simp [lintegral_indicator hΩ]

lemma strip_tiles (Ω : Set ℝ) (φ : ℝ → ℝ) (T : Set ℝ) (p : Fin 2 → ℝ)
    (hp : (∑' t : T, Ω.indicator (fun _ => (1 : ENNReal)) (p 0 - (t : ℝ))) = 1) :
    (∑' q : stripLattice T,
      (strip Ω φ).indicator (fun _ => (1 : ENNReal)) (p - (q : Fin 2 → ℝ))) = 1 := by
  have e0 : ∀ a b : ℝ, (finTwoArrowEquiv ℝ).symm (a, b) 0 = a := fun a b => by
    first
    | rfl
    | simp
  have e1 : ∀ a b : ℝ, (finTwoArrowEquiv ℝ).symm (a, b) 1 = b := fun a b => by
    first
    | rfl
    | simp
  have hmL : ∀ a b : ℝ, (finTwoArrowEquiv ℝ).symm (a, b) ∈ stripLattice T ↔
      a ∈ T ∧ ∃ k : ℤ, b = k := fun a b => by
    first
    | exact Iff.rfl
    | simp only [stripLattice, Set.mem_setOf_eq, e0, e1]
  have hmS : ∀ a b : ℝ, p - (finTwoArrowEquiv ℝ).symm (a, b) ∈ strip Ω φ ↔
      p 0 - a ∈ Ω ∧ φ (p 0 - a) ≤ p 1 - b ∧ p 1 - b < φ (p 0 - a) + 1 := fun a b => by
    first
    | exact Iff.rfl
    | simp only [strip, Set.mem_setOf_eq, Pi.sub_apply, e0, e1]
    | simp [strip, e0, e1]
  have inner : ∀ a : ℝ,
      (∑' b : ℝ, (stripLattice T).indicator
        (fun q => (strip Ω φ).indicator (fun _ => (1 : ENNReal)) (p - q))
        ((finTwoArrowEquiv ℝ).symm (a, b)))
      = T.indicator (fun t => Ω.indicator (fun _ => (1 : ENNReal)) (p 0 - t)) a := by
    intro a
    have hz : ∀ b : ℝ, b ≠ ((⌊p 1 - φ (p 0 - a)⌋ : ℤ) : ℝ) →
        (stripLattice T).indicator
          (fun q => (strip Ω φ).indicator (fun _ => (1 : ENNReal)) (p - q))
          ((finTwoArrowEquiv ℝ).symm (a, b)) = 0 := by
      intro b hb
      by_cases hL : (finTwoArrowEquiv ℝ).symm (a, b) ∈ stripLattice T
      · rw [ind_pos hL]
        have hS : p - (finTwoArrowEquiv ℝ).symm (a, b) ∉ strip Ω φ := by
          intro hS
          rw [hmS] at hS
          rw [hmL] at hL
          exact hb ((floor_key (p 1) (φ (p 0 - a)) b).1 ⟨hL.2, hS.2⟩)
        exact ind_neg hS _
      · exact ind_neg hL _
    rw [tsum_eq_single (((⌊p 1 - φ (p 0 - a)⌋ : ℤ) : ℝ)) hz]
    by_cases hT : a ∈ T
    · have hL : (finTwoArrowEquiv ℝ).symm (a, ((⌊p 1 - φ (p 0 - a)⌋ : ℤ) : ℝ))
          ∈ stripLattice T := (hmL a _).2 ⟨hT, _, rfl⟩
      rw [ind_pos hL, ind_pos hT]
      try beta_reduce
      by_cases hΩ : p 0 - a ∈ Ω
      · have hS : p - (finTwoArrowEquiv ℝ).symm (a, ((⌊p 1 - φ (p 0 - a)⌋ : ℤ) : ℝ))
            ∈ strip Ω φ :=
          (hmS a _).2 ⟨hΩ, ((floor_key (p 1) (φ (p 0 - a)) _).2 rfl).2⟩
        rw [ind_pos hS, ind_pos hΩ]
      · have hS : p - (finTwoArrowEquiv ℝ).symm (a, ((⌊p 1 - φ (p 0 - a)⌋ : ℤ) : ℝ))
            ∉ strip Ω φ := fun h => hΩ ((hmS a _).1 h).1
        rw [ind_neg hS, ind_neg hΩ]
    · have hL : (finTwoArrowEquiv ℝ).symm (a, ((⌊p 1 - φ (p 0 - a)⌋ : ℤ) : ℝ))
          ∉ stripLattice T := fun h => hT ((hmL a _).1 h).1
      rw [ind_neg hL, ind_neg hT]
  rw [tsum_subtype (stripLattice T)
    (fun q => (strip Ω φ).indicator (fun _ => (1 : ENNReal)) (p - q))]
  rw [← (finTwoArrowEquiv ℝ).symm.tsum_eq]
  rw [ENNReal.tsum_prod']
  rw [tsum_congr inner]
  rw [← tsum_subtype T (fun t => Ω.indicator (fun _ => (1 : ENNReal)) (p 0 - t))]
  exact hp

theorem main : Hypothesis → Result := by
  intro H Ω φ hΩ hφ hpos hfin hTile
  obtain ⟨T, hT⟩ := hTile
  have hvol := vol_strip Ω φ hΩ hφ
  have hpos' : 0 < volume (strip Ω φ) := by rw [hvol]; exact hpos
  have hfin' : volume (strip Ω φ) < ⊤ := by rw [hvol]; exact hfin
  refine (H 2 (Or.inr rfl) (strip Ω φ) (strip_meas Ω φ hΩ hφ) hpos' hfin').2 ?_
  refine ⟨stripLattice T, ?_⟩
  have h0 : Filter.Tendsto (fun p : Fin 2 → ℝ => p 0)
      (ae (volume : Measure (Fin 2 → ℝ))) (ae (volume : Measure ℝ)) := by
    first
    | exact Measure.tendsto_eval_ae_ae
    | exact (Measure.quasiMeasurePreserving_fst.tendsto_ae).comp
        (volume_preserving_finTwoArrow ℝ).quasiMeasurePreserving.tendsto_ae
  filter_upwards [h0.eventually hT] with p hp
  exact strip_tiles Ω φ T p hp
