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

def Result : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (timesN (2 ^ a)) μ μ →
    MeasurePreserving (timesN (3 ^ b)) μ μ →
    (∀ s : Set UnitAddCircle, MeasurableSet s →
      timesN (2 ^ a) ⁻¹' s = s → timesN (3 ^ b) ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0) →
    ((∀ s : Set UnitAddCircle, MeasurableSet s → μ s ≤ ((a : ENNReal) * b) * volume s) ∨
      ∃ F : Finset UnitAddCircle, μ ((F : Set UnitAddCircle)ᶜ) = 0)

-- @@ Proof
open MeasureTheory

lemma measurable_timesN (n : ℕ) : Measurable (timesN n) := by
  unfold timesN
  exact (continuous_nsmul n).measurable

lemma timesN_one : timesN 1 = id := by
  funext x
  show (1 : ℕ) • x = x
  exact one_nsmul x

lemma timesN_comp (m n : ℕ) : timesN m ∘ timesN n = timesN (m * n) := by
  funext x
  show m • (n • x) = (m * n) • x
  exact (mul_nsmul' x m n).symm

lemma preimage_pow_eq (m : ℕ) {s : Set UnitAddCircle} (h : timesN m ⁻¹' s = s) (j : ℕ) :
    timesN (m ^ j) ⁻¹' s = s := by
  induction j with
  | zero => rw [pow_zero, timesN_one, Set.preimage_id]
  | succ j ih => rw [pow_succ, ← timesN_comp, Set.preimage_comp, ih, h]

lemma map_sum_range {f : UnitAddCircle → UnitAddCircle} (hf : Measurable f)
    (ρ : ℕ → Measure UnitAddCircle) (k : ℕ) :
    Measure.map f (∑ j ∈ Finset.range k, ρ j) = ∑ j ∈ Finset.range k, Measure.map f (ρ j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Measure.map_add _ _ hf, ih]

lemma sum_range_shift {M : Type*} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) (h : g k = g 0) :
    ∑ j ∈ Finset.range k, g (j + 1) = ∑ j ∈ Finset.range k, g j := by
  cases k with
  | zero => simp
  | succ k =>
    have e1 : ∑ j ∈ Finset.range (k + 1), g (j + 1)
        = ∑ j ∈ Finset.range k, g (j + 1) + g (k + 1) :=
      Finset.sum_range_succ (fun j => g (j + 1)) k
    have e2 : ∑ j ∈ Finset.range (k + 1), g j = ∑ j ∈ Finset.range k, g (j + 1) + g 0 :=
      Finset.sum_range_succ' g k
    rw [e1, e2, h]

def avg (m k : ℕ) (ρ : Measure UnitAddCircle) : Measure UnitAddCircle :=
  ∑ j ∈ Finset.range k, Measure.map (timesN (m ^ j)) ρ

lemma map_avg_comm (n m k : ℕ) (ρ : Measure UnitAddCircle) :
    Measure.map (timesN n) (avg m k ρ) = avg m k (Measure.map (timesN n) ρ) := by
  unfold avg
  rw [map_sum_range (measurable_timesN n)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Measure.map_map (measurable_timesN n) (measurable_timesN (m ^ j)),
    Measure.map_map (measurable_timesN (m ^ j)) (measurable_timesN n),
    timesN_comp n (m ^ j), timesN_comp (m ^ j) n, Nat.mul_comm n (m ^ j)]

lemma map_avg_self (m k : ℕ) (ρ : Measure UnitAddCircle)
    (h : Measure.map (timesN (m ^ k)) ρ = ρ) :
    Measure.map (timesN m) (avg m k ρ) = avg m k ρ := by
  have step : ∀ j : ℕ, Measure.map (timesN m) (Measure.map (timesN (m ^ j)) ρ)
      = Measure.map (timesN (m ^ (j + 1))) ρ := by
    intro j
    rw [Measure.map_map (measurable_timesN m) (measurable_timesN (m ^ j)), timesN_comp,
      pow_succ']
  have hk0 : Measure.map (timesN (m ^ k)) ρ = Measure.map (timesN (m ^ 0)) ρ := by
    rw [h, pow_zero, timesN_one, Measure.map_id]
  unfold avg
  rw [map_sum_range (measurable_timesN m)]
  calc ∑ j ∈ Finset.range k, Measure.map (timesN m) (Measure.map (timesN (m ^ j)) ρ)
      = ∑ j ∈ Finset.range k, Measure.map (timesN (m ^ (j + 1))) ρ :=
        Finset.sum_congr rfl (fun j _ => step j)
    _ = ∑ j ∈ Finset.range k, Measure.map (timesN (m ^ j)) ρ :=
        sum_range_shift (fun j => Measure.map (timesN (m ^ j)) ρ) k hk0

lemma avg_apply (m k : ℕ) (ρ : Measure UnitAddCircle) {s : Set UnitAddCircle}
    (hs : MeasurableSet s) :
    avg m k ρ s = ∑ j ∈ Finset.range k, ρ (timesN (m ^ j) ⁻¹' s) := by
  unfold avg
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Measure.add_apply, ih,
      Measure.map_apply (measurable_timesN _) hs]

lemma avg_apply_inv (m k : ℕ) (ρ : Measure UnitAddCircle) {s : Set UnitAddCircle}
    (hs : MeasurableSet s) (h : timesN m ⁻¹' s = s) :
    avg m k ρ s = (k : ENNReal) * ρ s := by
  rw [avg_apply m k ρ hs]
  simp only [preimage_pow_eq m h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma le_avg (m : ℕ) {k : ℕ} (hk : 0 < k) (ρ : Measure UnitAddCircle) {s : Set UnitAddCircle}
    (hs : MeasurableSet s) : ρ s ≤ avg m k ρ s := by
  rw [avg_apply m k ρ hs]
  calc ρ s = ρ (timesN (m ^ 0) ⁻¹' s) := by rw [pow_zero, timesN_one, Set.preimage_id]
    _ ≤ ∑ j ∈ Finset.range k, ρ (timesN (m ^ j) ⁻¹' s) :=
      Finset.single_le_sum (f := fun j => ρ (timesN (m ^ j) ⁻¹' s))
        (fun _ _ => by first | exact zero_le | exact bot_le) (Finset.mem_range.2 hk)

lemma hab0 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ((a : ENNReal) * b) ≠ 0 := by
  have h1 : (a : ENNReal) ≠ 0 := by exact_mod_cast ha.ne'
  have h2 : (b : ENNReal) ≠ 0 := by exact_mod_cast hb.ne'
  exact mul_ne_zero h1 h2

lemma habtop (a b : ℕ) : ((a : ENNReal) * b) ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top a) (ENNReal.natCast_ne_top b)

def nu (a b : ℕ) (μ : Measure UnitAddCircle) : Measure UnitAddCircle :=
  ((a : ENNReal) * b)⁻¹ • avg 2 a (avg 3 b μ)

lemma nu_prob {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (μ : Measure UnitAddCircle)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (nu a b μ) := by
  constructor
  unfold nu
  rw [Measure.smul_apply, smul_eq_mul,
    avg_apply_inv 2 a (avg 3 b μ) MeasurableSet.univ Set.preimage_univ,
    avg_apply_inv 3 b μ MeasurableSet.univ Set.preimage_univ, measure_univ, mul_one,
    ENNReal.inv_mul_cancel (hab0 ha hb) (habtop a b)]

lemma nu_mp2 (a b : ℕ) (μ : Measure UnitAddCircle)
    (h2 : MeasurePreserving (timesN (2 ^ a)) μ μ) :
    MeasurePreserving (timesN 2) (nu a b μ) (nu a b μ) := by
  refine ⟨measurable_timesN 2, ?_⟩
  unfold nu
  rw [Measure.map_smul,
    map_avg_self 2 a (avg 3 b μ) (by rw [map_avg_comm, h2.map_eq])]
  all_goals first | exact (measurable_timesN 2).aemeasurable | rfl

lemma nu_mp3 (a b : ℕ) (μ : Measure UnitAddCircle)
    (h3 : MeasurePreserving (timesN (3 ^ b)) μ μ) :
    MeasurePreserving (timesN 3) (nu a b μ) (nu a b μ) := by
  refine ⟨measurable_timesN 3, ?_⟩
  unfold nu
  rw [Measure.map_smul, map_avg_comm, map_avg_self 3 b μ h3.map_eq]
  all_goals first | exact (measurable_timesN 3).aemeasurable | rfl

lemma nu_apply_inv {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (μ : Measure UnitAddCircle)
    {s : Set UnitAddCircle} (hs : MeasurableSet s)
    (h2 : timesN 2 ⁻¹' s = s) (h3 : timesN 3 ⁻¹' s = s) : nu a b μ s = μ s := by
  unfold nu
  rw [Measure.smul_apply, smul_eq_mul, avg_apply_inv 2 a (avg 3 b μ) hs h2,
    avg_apply_inv 3 b μ hs h3, ← mul_assoc (a : ENNReal), ← mul_assoc,
    ENNReal.inv_mul_cancel (hab0 ha hb) (habtop a b), one_mul]

lemma nu_erg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (μ : Measure UnitAddCircle)
    (herg : ∀ s : Set UnitAddCircle, MeasurableSet s →
      timesN (2 ^ a) ⁻¹' s = s → timesN (3 ^ b) ⁻¹' s = s → μ s = 0 ∨ μ sᶜ = 0) :
    JointlyErgodic23 (nu a b μ) := by
  unfold JointlyErgodic23
  intro s hs h2 h3
  have h2c : timesN 2 ⁻¹' sᶜ = sᶜ := by rw [Set.preimage_compl, h2]
  have h3c : timesN 3 ⁻¹' sᶜ = sᶜ := by rw [Set.preimage_compl, h3]
  rw [nu_apply_inv ha hb μ hs h2 h3, nu_apply_inv ha hb μ hs.compl h2c h3c]
  exact herg s hs (preimage_pow_eq 2 h2 a) (preimage_pow_eq 3 h3 b)

lemma le_mul_nu {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (μ : Measure UnitAddCircle)
    {s : Set UnitAddCircle} (hs : MeasurableSet s) :
    μ s ≤ ((a : ENNReal) * b) * nu a b μ s := by
  have h1 : μ s ≤ avg 3 b μ s := le_avg 3 hb μ hs
  have h2 : avg 3 b μ s ≤ avg 2 a (avg 3 b μ) s := le_avg 2 ha (avg 3 b μ) hs
  have h3 : ((a : ENNReal) * b) * nu a b μ s = avg 2 a (avg 3 b μ) s := by
    unfold nu
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (hab0 ha hb) (habtop a b), one_mul]
  rw [h3]
  exact h1.trans h2

theorem main : Hypothesis → Result := by
  intro hH
  unfold Hypothesis at hH
  unfold Result
  intro a b ha hb μ hμ h2 h3 herg
  haveI := hμ
  rcases hH (nu a b μ) (nu_prob ha hb μ) (nu_mp2 a b μ h2) (nu_mp3 a b μ h3)
      (nu_erg ha hb μ herg) with hvol | ⟨F, hF⟩
  · left
    intro s hs
    have key := le_mul_nu ha hb μ hs
    rw [hvol] at key
    exact key
  · right
    refine ⟨F, ?_⟩
    have hFm : MeasurableSet ((F : Set UnitAddCircle)ᶜ) :=
      F.finite_toSet.measurableSet.compl
    have key := le_mul_nu ha hb μ hFm
    rw [hF, mul_zero] at key
    exact nonpos_iff_eq_zero.mp key
