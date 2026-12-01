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

/-- For every pair of powers `2^a, 3^b` (a, b ≥ 1): a probability measure on the circle that
is invariant and jointly ergodic under `×2^a` and `×3^b` either is absolutely continuous with
density at most `a*b`, or is supported on a finite set. -/
def Result : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
      MeasurePreserving (timesN (2 ^ a)) μ μ →
      MeasurePreserving (timesN (3 ^ b)) μ μ →
      (∀ s : Set UnitAddCircle, MeasurableSet s →
        timesN (2 ^ a) ⁻¹' s = s → timesN (3 ^ b) ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0) →
      (μ ≤ ((a * b : ℕ) : ENNReal) • volume ∨
        ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Proof
open MeasureTheory

lemma timesN_measurable (n : ℕ) : Measurable (timesN n) := by
  unfold timesN
  exact (continuous_nsmul n).measurable

lemma timesN_mul (m n : ℕ) : timesN (m * n) = timesN n ∘ timesN m := by
  funext x
  show (m * n) • x = n • (m • x)
  rw [mul_comm, mul_smul]

lemma timesN_mul_preimage (m n : ℕ) (s : Set UnitAddCircle) :
    timesN (m * n) ⁻¹' s = timesN m ⁻¹' (timesN n ⁻¹' s) := by
  rw [timesN_mul]; rfl

lemma preimage_pow_eq {m : ℕ} {s : Set UnitAddCircle} (h : timesN m ⁻¹' s = s) (i : ℕ) :
    timesN (m ^ i) ⁻¹' s = s := by
  induction i with
  | zero => ext x; simp [timesN]
  | succ i ih => rw [pow_succ, timesN_mul_preimage, h, ih]

lemma mp_preimage {m : ℕ} {μ : Measure UnitAddCircle} (h : MeasurePreserving (timesN m) μ μ)
    {t : Set UnitAddCircle} (ht : MeasurableSet t) : μ (timesN m ⁻¹' t) = μ t := by
  rw [← Measure.map_apply (timesN_measurable m) ht, h.map_eq]

lemma sum_range_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) (ha : 1 ≤ a)
    (h : f a = f 0) : ∑ i ∈ Finset.range a, f (i + 1) = ∑ i ∈ Finset.range a, f i := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have e1 : ∑ i ∈ Finset.range (c + 1), f (i + 1)
      = ∑ i ∈ Finset.range c, f (i + 1) + f (c + 1) :=
    Finset.sum_range_succ (fun i => f (i + 1)) c
  have e2 : ∑ i ∈ Finset.range (c + 1), f i = ∑ i ∈ Finset.range c, f (i + 1) + f 0 :=
    Finset.sum_range_succ' f c
  rw [e1, e2, h]

lemma sum_meas_apply {ι : Type*} (I : Finset ι) (f : ι → Measure UnitAddCircle)
    (s : Set UnitAddCircle) : (∑ i ∈ I, f i) s = ∑ i ∈ I, f i s := by
  classical
  refine Finset.induction_on I ?_ ?_
  · simp
  · intro x J hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Measure.add_apply, ih]

/-- Sum of the pushforwards of `μ` under `×(2^i 3^j)`, `i < a`, `j < b`. -/
def avgSum (μ : Measure UnitAddCircle) (a b : ℕ) : Measure UnitAddCircle :=
  ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, μ.map (timesN (2 ^ i * 3 ^ j))

lemma avgSum_apply (μ : Measure UnitAddCircle) (a b : ℕ) {s : Set UnitAddCircle}
    (hs : MeasurableSet s) :
    avgSum μ a b s = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
      μ (timesN (2 ^ i * 3 ^ j) ⁻¹' s) := by
  unfold avgSum
  rw [sum_meas_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_meas_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Measure.map_apply (timesN_measurable _) hs

theorem main : Hypothesis → Result := by
  intro H a b ha hb μ hμ h2 h3 herg
  obtain ⟨c, hc⟩ : ∃ c : ENNReal, c = ((a * b : ℕ) : ENNReal) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]
    have h1 := Nat.mul_le_mul ha hb
    exact Nat.cast_ne_zero.mpr (by omega)
  have hctop : c ≠ ⊤ := by
    rw [hc]
    first
    | exact ENNReal.natCast_ne_top _
    | simp
  obtain ⟨ν, hν⟩ : ∃ ν : Measure UnitAddCircle, ν = c⁻¹ • avgSum μ a b := ⟨_, rfl⟩
  have hνapply : ∀ s, ν s = c⁻¹ * avgSum μ a b s := fun s => by
    rw [hν]
    first
    | (rw [Measure.smul_apply, smul_eq_mul])
    | simp
  have hSν : ∀ s, avgSum μ a b s = c * ν s := fun s => by
    rw [hνapply, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
  have hSuniv : avgSum μ a b Set.univ = c := by
    rw [avgSum_apply μ a b MeasurableSet.univ]
    simp only [Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    rw [hc, Nat.cast_mul]
  have hνprob : IsProbabilityMeasure ν :=
    ⟨by rw [hνapply, hSuniv]; exact ENNReal.inv_mul_cancel hc0 hctop⟩
  have hpres2 : ∀ s, MeasurableSet s → avgSum μ a b (timesN 2 ⁻¹' s) = avgSum μ a b s := by
    intro s hs
    rw [avgSum_apply μ a b (timesN_measurable 2 hs), avgSum_apply μ a b hs]
    have e : ∀ i j : ℕ, μ (timesN (2 ^ i * 3 ^ j) ⁻¹' (timesN 2 ⁻¹' s))
        = μ (timesN (2 ^ (i + 1) * 3 ^ j) ⁻¹' s) := by
      intro i j
      rw [← timesN_mul_preimage, show 2 ^ i * 3 ^ j * 2 = 2 ^ (i + 1) * 3 ^ j by ring]
    simp only [e]
    have hfa : ∑ j ∈ Finset.range b, μ (timesN (2 ^ a * 3 ^ j) ⁻¹' s)
        = ∑ j ∈ Finset.range b, μ (timesN (2 ^ 0 * 3 ^ j) ⁻¹' s) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [timesN_mul_preimage (2 ^ a) (3 ^ j) s,
        mp_preimage h2 (timesN_measurable (3 ^ j) hs), pow_zero, one_mul]
    exact sum_range_shift
      (fun i => ∑ j ∈ Finset.range b, μ (timesN (2 ^ i * 3 ^ j) ⁻¹' s)) a ha hfa
  have hpres3 : ∀ s, MeasurableSet s → avgSum μ a b (timesN 3 ⁻¹' s) = avgSum μ a b s := by
    intro s hs
    rw [avgSum_apply μ a b (timesN_measurable 3 hs), avgSum_apply μ a b hs]
    have e : ∀ i j : ℕ, μ (timesN (2 ^ i * 3 ^ j) ⁻¹' (timesN 3 ⁻¹' s))
        = μ (timesN (2 ^ i * 3 ^ (j + 1)) ⁻¹' s) := by
      intro i j
      rw [← timesN_mul_preimage, show 2 ^ i * 3 ^ j * 3 = 2 ^ i * 3 ^ (j + 1) by ring]
    simp only [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfb : μ (timesN (2 ^ i * 3 ^ b) ⁻¹' s) = μ (timesN (2 ^ i * 3 ^ 0) ⁻¹' s) := by
      rw [mul_comm (2 ^ i) (3 ^ b), timesN_mul_preimage (3 ^ b) (2 ^ i) s,
        mp_preimage h3 (timesN_measurable (2 ^ i) hs), pow_zero, mul_one]
    exact sum_range_shift (fun j => μ (timesN (2 ^ i * 3 ^ j) ⁻¹' s)) b hb hfb
  have mp2 : MeasurePreserving (timesN 2) ν ν := by
    refine ⟨timesN_measurable 2, ?_⟩
    ext s hs
    rw [Measure.map_apply (timesN_measurable 2) hs, hνapply, hνapply, hpres2 s hs]
  have mp3 : MeasurePreserving (timesN 3) ν ν := by
    refine ⟨timesN_measurable 3, ?_⟩
    ext s hs
    rw [Measure.map_apply (timesN_measurable 3) hs, hνapply, hνapply, hpres3 s hs]
  have inv : ∀ t : Set UnitAddCircle, timesN 2 ⁻¹' t = t → timesN 3 ⁻¹' t = t →
      ∀ i j : ℕ, timesN (2 ^ i * 3 ^ j) ⁻¹' t = t := by
    intro t h2' h3' i j
    rw [timesN_mul_preimage, preimage_pow_eq h3' j, preimage_pow_eq h2' i]
  have hνs : ∀ t : Set UnitAddCircle, MeasurableSet t → timesN 2 ⁻¹' t = t →
      timesN 3 ⁻¹' t = t → ν t = μ t := by
    intro t ht h2' h3'
    rw [hνapply, avgSum_apply μ a b ht]
    simp only [inv t h2' h3']
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc (a : ENNReal), ← Nat.cast_mul, ← hc, ← mul_assoc,
      ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  have herg' : JointlyErgodic23 ν := by
    intro s hs hs2 hs3
    have hsc2 : timesN 2 ⁻¹' sᶜ = sᶜ := by rw [Set.preimage_compl, hs2]
    have hsc3 : timesN 3 ⁻¹' sᶜ = sᶜ := by rw [Set.preimage_compl, hs3]
    rw [hνs s hs hs2 hs3, hνs sᶜ hs.compl hsc2 hsc3]
    exact herg s hs (preimage_pow_eq hs2 a) (preimage_pow_eq hs3 b)
  have hμS : ∀ s, MeasurableSet s → μ s ≤ avgSum μ a b s := by
    intro s hs
    rw [avgSum_apply μ a b hs]
    have h00 : μ s = μ (timesN (2 ^ 0 * 3 ^ 0) ⁻¹' s) := by
      congr 1; ext x; simp [timesN]
    calc μ s = μ (timesN (2 ^ 0 * 3 ^ 0) ⁻¹' s) := h00
      _ ≤ ∑ j ∈ Finset.range b, μ (timesN (2 ^ 0 * 3 ^ j) ⁻¹' s) :=
          Finset.single_le_sum (f := fun j => μ (timesN (2 ^ 0 * 3 ^ j) ⁻¹' s))
            (fun _ _ => by first | positivity | simp) (Finset.mem_range.mpr (by omega))
      _ ≤ ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, μ (timesN (2 ^ i * 3 ^ j) ⁻¹' s) :=
          Finset.single_le_sum
            (f := fun i => ∑ j ∈ Finset.range b, μ (timesN (2 ^ i * 3 ^ j) ⁻¹' s))
            (fun _ _ => by first | positivity | simp) (Finset.mem_range.mpr (by omega))
  rcases H ν hνprob mp2 mp3 herg' with hvol | ⟨F, hF⟩
  · left
    refine Measure.le_iff.mpr fun s hs => ?_
    have hsm : (((a * b : ℕ) : ENNReal) • volume) s = ((a * b : ℕ) : ENNReal) * volume s := by
      first
      | (rw [Measure.smul_apply, smul_eq_mul])
      | simp
    rw [hsm, ← hc, ← hvol, ← hSν]
    exact hμS s hs
  · right
    have hFm : MeasurableSet ((F : Set UnitAddCircle)ᶜ) :=
      (Set.Finite.measurableSet F.finite_toSet).compl
    refine ⟨F, le_antisymm ?_ (by first | positivity | simp)⟩
    calc μ ((F : Set UnitAddCircle)ᶜ) ≤ avgSum μ a b ((F : Set UnitAddCircle)ᶜ) := hμS _ hFm
      _ = c * ν ((F : Set UnitAddCircle)ᶜ) := hSν _
      _ = 0 := by rw [hF, mul_zero]
