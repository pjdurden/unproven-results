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

/-- Diagonal multiplication by `n` on the `d`-torus. -/
def torusTimes (d n : ℕ) : (Fin d → UnitAddCircle) → (Fin d → UnitAddCircle) :=
  fun x i => n • x i

/-- Joint ergodicity of a measure on the `d`-torus for the diagonal ×2, ×3 action. -/
def TorusJointlyErgodic23 (d : ℕ) (ν : Measure (Fin d → UnitAddCircle)) : Prop :=
  ∀ s : Set (Fin d → UnitAddCircle), MeasurableSet s →
    torusTimes d 2 ⁻¹' s = s → torusTimes d 3 ⁻¹' s = s → ν s = 0 ∨ ν sᶜ = 0

/-- The character projection `x ↦ ∑ aᵢ xᵢ` from the `d`-torus to the circle. -/
def charProj (d : ℕ) (a : Fin d → ℤ) : (Fin d → UnitAddCircle) → UnitAddCircle :=
  fun x => ∑ i, a i • x i

def Result : Prop :=
  ∀ (d : ℕ) (ν : Measure (Fin d → UnitAddCircle)), IsProbabilityMeasure ν →
    MeasurePreserving (torusTimes d 2) ν ν →
    MeasurePreserving (torusTimes d 3) ν ν →
    TorusJointlyErgodic23 d ν →
    ∀ a : Fin d → ℤ,
      ν.map (charProj d a) = volume ∨
      ∃ F : Finset UnitAddCircle, ν.map (charProj d a) ((F : Set UnitAddCircle)ᶜ) = 0

-- @@ Proof
open MeasureTheory

lemma charProj_continuous (d : ℕ) (a : Fin d → ℤ) : Continuous (charProj d a) := by
  unfold charProj
  first
    | fun_prop
    | exact continuous_finset_sum _ (fun i _ => (continuous_apply i).zsmul (a i))
    | exact Continuous.finset_sum _ (fun i _ => (continuous_apply i).zsmul (a i))

lemma timesN_continuous (n : ℕ) : Continuous (timesN n) := by
  unfold timesN
  exact continuous_id.nsmul n

lemma charProj_comm (d n : ℕ) (a : Fin d → ℤ) (x : Fin d → UnitAddCircle) :
    charProj d a (torusTimes d n x) = timesN n (charProj d a x) := by
  simp only [charProj, torusTimes, timesN, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, mul_comm]

lemma comp_eq (d n : ℕ) (a : Fin d → ℤ) :
    timesN n ∘ charProj d a = charProj d a ∘ torusTimes d n :=
  funext fun x => (charProj_comm d n a x).symm

theorem main : Hypothesis → Result := by
  intro H d ν hν h2 h3 herg a
  have hmeas : Measurable (charProj d a) := (charProj_continuous d a).measurable
  have hpres : ∀ n : ℕ, MeasurePreserving (torusTimes d n) ν ν →
      MeasurePreserving (timesN n) (ν.map (charProj d a)) (ν.map (charProj d a)) := by
    intro n hn
    refine ⟨(timesN_continuous n).measurable, ?_⟩
    rw [Measure.map_map (timesN_continuous n).measurable hmeas, comp_eq d n a,
      ← Measure.map_map hmeas hn.measurable, hn.map_eq]
  have hinv : ∀ n : ℕ, ∀ s : Set UnitAddCircle, timesN n ⁻¹' s = s →
      torusTimes d n ⁻¹' (charProj d a ⁻¹' s) = charProj d a ⁻¹' s := by
    intro n s hs
    rw [← Set.preimage_comp, ← comp_eq d n a, Set.preimage_comp, hs]
  have herg' : JointlyErgodic23 (ν.map (charProj d a)) := by
    intro s hs hs2 hs3
    have hpre : MeasurableSet (charProj d a ⁻¹' s) := hmeas hs
    rcases herg _ hpre (hinv 2 s hs2) (hinv 3 s hs3) with h | h
    · left
      rw [Measure.map_apply hmeas hs]
      exact h
    · right
      rw [Measure.map_apply hmeas hs.compl, Set.preimage_compl]
      exact h
  have hP : IsProbabilityMeasure (ν.map (charProj d a)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  exact H _ hP (hpres 2 h2) (hpres 3 h3) herg'
