-- @@ Hyp
open MeasureTheory

/-- Multiplication by `n` on the circle `ℝ/ℤ` (as `UnitAddCircle = AddCircle 1`). -/
def timesN (n : ℕ) : UnitAddCircle → UnitAddCircle := fun x => n • x

/-- `μ` is ergodic for the joint ×2, ×3 action: every measurable set that is
invariant under both maps is null or conull. -/
def JointlyErgodic23 (μ : Measure UnitAddCircle) : Prop :=
  ∀ s : Set UnitAddCircle, MeasurableSet s →
    timesN 2 ⁻¹' s = s → timesN 3 ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0

/-- Furstenberg's ×2 ×3 conjecture: an ergodic Borel probability measure on the circle
that is invariant under ×2 and ×3 is either Lebesgue (Haar) measure or is supported
on a finite set. -/
def Hypothesis : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN 2) μ μ →
    MeasurePreserving (timesN 3) μ μ →
    JointlyErgodic23 μ →
    (μ = volume ∨ ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Stmt
open MeasureTheory

/-- Diagonal multiplication by `n` on the torus `(ℝ/ℤ)^d`. -/
def torusTimes (d n : ℕ) : (Fin d → UnitAddCircle) → (Fin d → UnitAddCircle) :=
  fun x i => n • x i

/-- Joint ergodicity for the diagonal ×2, ×3 action on the torus. -/
def TorusJointlyErgodic23 {d : ℕ} (ν : Measure (Fin d → UnitAddCircle)) : Prop :=
  ∀ s : Set (Fin d → UnitAddCircle), MeasurableSet s →
    torusTimes d 2 ⁻¹' s = s → torusTimes d 3 ⁻¹' s = s → ν s = 0 ∨ ν sᶜ = 0

/-- The integer linear form `x ↦ a₁ x₁ + ⋯ + a_d x_d` from the torus to the circle. -/
def charMap {d : ℕ} (a : Fin d → ℤ) : (Fin d → UnitAddCircle) → UnitAddCircle :=
  fun x => ∑ i, a i • x i

/-- Every integer linear projection of a jointly ergodic diagonal ×2 ×3-invariant
probability measure on a torus is Lebesgue measure or is finitely supported. -/
def Result : Prop :=
  ∀ (d : ℕ) (ν : Measure (Fin d → UnitAddCircle)), IsProbabilityMeasure ν →
    MeasurePreserving (torusTimes d 2) ν ν →
    MeasurePreserving (torusTimes d 3) ν ν →
    TorusJointlyErgodic23 ν →
    ∀ a : Fin d → ℤ,
      (ν.map (charMap a) = volume ∨
        ∃ F : Finset UnitAddCircle, ν.map (charMap a) ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Proof
open MeasureTheory

lemma charMap_continuous {d : ℕ} (a : Fin d → ℤ) : Continuous (charMap a) := by
  unfold charMap
  first
  | fun_prop
  | exact Continuous.finset_sum _ (fun i _ => (continuous_apply i).zsmul (a i))
  | exact continuous_finset_sum _ (fun i _ => (continuous_apply i).zsmul (a i))

lemma charMap_measurable {d : ℕ} (a : Fin d → ℤ) : Measurable (charMap a) :=
  (charMap_continuous a).measurable

lemma timesN_measurable (n : ℕ) : Measurable (timesN n) := by
  unfold timesN
  exact (continuous_id.nsmul n).measurable

lemma charMap_comm {d : ℕ} (a : Fin d → ℤ) (n : ℕ) (x : Fin d → UnitAddCircle) :
    charMap a (torusTimes d n x) = timesN n (charMap a x) := by
  show ∑ i, a i • (n • x i) = n • ∑ i, a i • x i
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact smul_comm (a i) n (x i)

lemma charMap_comp {d : ℕ} (a : Fin d → ℤ) (n : ℕ) :
    charMap a ∘ torusTimes d n = timesN n ∘ charMap a := by
  funext x
  exact charMap_comm a n x

lemma preimage_invariant {d : ℕ} (a : Fin d → ℤ) (n : ℕ) (s : Set UnitAddCircle)
    (hn : timesN n ⁻¹' s = s) :
    torusTimes d n ⁻¹' (charMap a ⁻¹' s) = charMap a ⁻¹' s := by
  rw [← Set.preimage_comp, charMap_comp a n, Set.preimage_comp, hn]

lemma map_preserving {d : ℕ} (ν : Measure (Fin d → UnitAddCircle)) (a : Fin d → ℤ)
    (n : ℕ) (hn : MeasurePreserving (torusTimes d n) ν ν) :
    MeasurePreserving (timesN n) (ν.map (charMap a)) (ν.map (charMap a)) := by
  refine ⟨timesN_measurable n, ?_⟩
  rw [Measure.map_map (timesN_measurable n) (charMap_measurable a), ← charMap_comp a n,
    ← Measure.map_map (charMap_measurable a) hn.measurable, hn.map_eq]

theorem main : Hypothesis → Result := by
  intro hH d ν hP h2 h3 hE a
  have hm := charMap_measurable a
  have hPμ : IsProbabilityMeasure (ν.map (charMap a)) := by
    first
    | infer_instance
    | exact Measure.isProbabilityMeasure_map hm.aemeasurable
    | exact isProbabilityMeasure_map hm.aemeasurable
  have herg : JointlyErgodic23 (ν.map (charMap a)) := by
    intro s hs h2s h3s
    rw [Measure.map_apply hm hs, Measure.map_apply hm hs.compl, Set.preimage_compl]
    exact hE _ (hm hs) (preimage_invariant a 2 s h2s) (preimage_invariant a 3 s h3s)
  exact hH _ hPμ (map_preserving ν a 2 h2) (map_preserving ν a 3 h3) herg
