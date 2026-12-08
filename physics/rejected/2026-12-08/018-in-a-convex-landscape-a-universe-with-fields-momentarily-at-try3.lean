-- @@ Hyp
/-!
Swampland de Sitter conjecture (Obied–Ooguri–Spodyneiko–Vafa 2018), qualitative form.

A `World` is the low-energy effective field theory (EFT) of a theory of quantum gravity:
`n` real scalar fields with a flat field-space metric, a scalar potential `V` (in Planck
units with reduced Planck mass `Mpl`), minimally coupled to Einstein gravity in a flat
FRW universe. The fields also record one cosmological background solution `φ(t), H(t)`.
These fields satisfy the Klein–Gordon equations and the Friedmann constraint.
They are modelling assumptions only. They say nothing about de Sitter vacua.

The hypothesis says there is no metastable de Sitter vacuum: no point of field space is a
local minimum of `V` with strictly positive vacuum energy. Any positive potential energy
must therefore roll.
-/

/-- Low-energy EFT of a quantum-gravity theory: scalar fields plus gravity, together with
one FRW background solution. -/
structure World : Type where
  /-- number of real scalar fields (moduli) -/
  n : ℕ
  /-- scalar potential on field space `ℝⁿ` (flat metric) -/
  V : (Fin n → ℝ) → ℝ
  V_smooth : ContDiff ℝ 2 V
  /-- reduced Planck mass -/
  Mpl : ℝ
  Mpl_pos : 0 < Mpl
  /-- a homogeneous cosmological field trajectory -/
  φ : ℝ → Fin n → ℝ
  /-- Hubble rate along that trajectory -/
  H : ℝ → ℝ
  φ_smooth : ContDiff ℝ 2 φ
  /-- Klein–Gordon equations in FRW: `φᵢ'' + 3 H φᵢ' + ∂ᵢV(φ) = 0` -/
  KG : ∀ t (i : Fin n),
    deriv (deriv (fun s => φ s i)) t + 3 * H t * deriv (fun s => φ s i) t
      + fderiv ℝ V (φ t) (Pi.single i 1) = 0
  /-- Friedmann constraint: `3 Mpl² H² = ½ |φ'|² + V(φ)` -/
  friedmann : ∀ t,
    3 * Mpl ^ 2 * H t ^ 2 = (∑ i, (deriv (fun s => φ s i) t) ^ 2) / 2 + V (φ t)

/-- No metastable de Sitter vacuum: no local minimum of the potential has positive
vacuum energy. -/
def Hypothesis (w : World) : Prop :=
  ¬ ∃ p : Fin w.n → ℝ, IsLocalMin w.V p ∧ 0 < w.V p

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 0, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 0,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  rintro ⟨p, _, hp⟩
  simp at hp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  simp only [Hypothesis, not_not]
  exact ⟨0, isLocalMin_const, by norm_num⟩

-- @@ Stmt
/-- In a convex landscape, at any instant when all fields have zero velocity and zero
acceleration, the universe is not expanding and the vacuum energy vanishes. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V → ∀ t : ℝ,
    (∀ i, deriv (fun s => w.φ s i) t = 0) →
    (∀ i, deriv (deriv (fun s => w.φ s i)) t = 0) →
    w.H t = 0 ∧ w.V (w.φ t) = 0

-- @@ Proof
theorem clm_zero_of_basis {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ)
    (h : ∀ i, L (Pi.single i 1) = 0) : L = 0 := by
  refine ContinuousLinearMap.ext (fun v => ?_)
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : Fin n → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ContinuousLinearMap.zero_apply, hv, map_sum]
  simp [h]

theorem convex_crit_min {n : ℕ} (V : (Fin n → ℝ) → ℝ) (hconv : ConvexOn ℝ Set.univ V)
    (hdiff : Differentiable ℝ V) (x : Fin n → ℝ) (hgrad : fderiv ℝ V x = 0)
    (y : Fin n → ℝ) : V x ≤ V y := by
  set d : Fin n → ℝ := y - x with hd
  have hl : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
  have hx : x + (0:ℝ) • d = x := by simp
  have hfd : HasFDerivAt V (0 : (Fin n → ℝ) →L[ℝ] ℝ) (x + (0:ℝ) • d) := by
    rw [hx, ← hgrad]
    exact (hdiff x).hasFDerivAt
  have hg0 := hfd.comp_hasDerivAt (0:ℝ) hl
  have hg1 := hg0.congr_deriv (show ((0 : (Fin n → ℝ) →L[ℝ] ℝ) d) = 0 by simp)
  have hg : HasDerivAt (fun s : ℝ => V (x + s • d)) 0 0 := hg1
  have htend := hg.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
      t⁻¹ • (V (x + (0 + t) • d) - V (x + (0:ℝ) • d)) ≤ V y - V x := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht0 ht1
    have ht0' : 0 < t := ht0
    have ht1' : t < 1 := ht1
    have hc := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (show (0:ℝ) ≤ 1 - t by linarith) ht0'.le (show 1 - t + t = (1:ℝ) by ring)
    have hpt : (1 - t) • x + t • y = x + t • d := by
      rw [hd, sub_smul, one_smul, smul_sub]; abel
    rw [hpt, smul_eq_mul, smul_eq_mul] at hc
    have key : V (x + t • d) - V x ≤ t * (V y - V x) := by linarith
    rw [zero_add, zero_smul, add_zero, smul_eq_mul]
    calc t⁻¹ * (V (x + t • d) - V x) ≤ t⁻¹ * (t * (V y - V x)) :=
          mul_le_mul_of_nonneg_left key (inv_nonneg.mpr ht0'.le)
      _ = V y - V x := by rw [← mul_assoc, inv_mul_cancel₀ ht0'.ne', one_mul]
  have := le_of_tendsto htend hev
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hconv t hv ha
  have hgradi : ∀ i, fderiv ℝ w.V (w.φ t) (Pi.single i 1) = 0 := by
    intro i
    have := w.KG t i
    rw [hv i, ha i] at this
    simpa using this
  have hgrad := clm_zero_of_basis _ hgradi
  have hdiff : Differentiable ℝ w.V :=
    w.V_smooth.differentiable (by norm_num)
  have hmin : IsLocalMin w.V (w.φ t) :=
    Filter.Eventually.of_forall (convex_crit_min w.V hconv hdiff _ hgrad)
  have hle : w.V (w.φ t) ≤ 0 := by
    by_contra h
    exact hH ⟨_, hmin, not_le.mp h⟩
  have hsum : (∑ i, (deriv (fun s => w.φ s i) t) ^ 2) = 0 := by simp [hv]
  have hF := w.friedmann t
  rw [hsum, zero_div, zero_add] at hF
  have hM : 0 < 3 * w.Mpl ^ 2 := by have := w.Mpl_pos; positivity
  have h3 : 3 * w.Mpl ^ 2 * w.H t ^ 2 ≤ 0 := hF.le.trans hle
  have hH2 : w.H t ^ 2 ≤ 0 := by
    by_contra hc
    have := mul_pos hM (not_le.mp hc)
    linarith
  have hH0 : w.H t = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hH2 (sq_nonneg _))
  refine ⟨hH0, ?_⟩
  rw [← hF, hH0]
  ring

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  have := h (convexOn_const 3 convex_univ) 0 (fun i => i.elim0) (fun i => i.elim0)
  norm_num at this
