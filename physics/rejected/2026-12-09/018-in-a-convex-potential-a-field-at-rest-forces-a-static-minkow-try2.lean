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
/-- In a convex potential, a cosmology whose fields stay at rest must be static Minkowski:
the Hubble rate vanishes for all time, the resting point has zero vacuum energy, and the
potential is non-negative on all of field space. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V → (∀ t, w.φ t = w.φ 0) →
    (∀ t, w.H t = 0) ∧ w.V (w.φ 0) = 0 ∧ ∀ x, 0 ≤ w.V x

-- @@ Proof
lemma static_grad (w : World) (hs : ∀ t, w.φ t = w.φ 0) (i : Fin w.n) :
    fderiv ℝ w.V (w.φ 0) (Pi.single i 1) = 0 := by
  have hf : (fun s => w.φ s i) = fun _ => w.φ 0 i := by
    funext s; rw [hs s]
  have h := w.KG 0 i
  rw [hf] at h
  simpa using h

lemma clm_zero_of_single {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ)
    (h : ∀ i, L (Pi.single i 1) = 0) : L = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : Fin n → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ContinuousLinearMap.zero_apply, hv, map_sum]
  simp [h, map_smul, smul_eq_mul]

lemma convex_crit_min {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hc : ConvexOn ℝ Set.univ f)
    {p : Fin n → ℝ} (hd : DifferentiableAt ℝ f p) (h0 : fderiv ℝ f p = 0)
    (x : Fin n → ℝ) : f p ≤ f x := by
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, v = x - p := ⟨_, rfl⟩
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have h1 : HasFDerivAt f (fderiv ℝ f p) (p + (0:ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  have h2 := HasFDerivAt.comp_hasDerivAt (hl := h1) (hf := hline)
  rw [h0, ContinuousLinearMap.zero_apply] at h2
  have hT := h2.tendsto_slope_zero_right
  have key : (0:ℝ) ≤ f x - f p := by
    refine le_of_tendsto hT ?_
    have e1 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
    have e2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
    filter_upwards [e1, e2] with t ht1 ht0
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    have hconv := hc.2 (Set.mem_univ p) (Set.mem_univ x)
      (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring : (1 - t) + t = 1)
    have heq : (1 - t) • p + t • x = p + t • v := by
      subst hv
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [heq, smul_eq_mul, smul_eq_mul] at hconv
    have hid : (1 - t) * f p + t * f x - f p = t * (f x - f p) := by ring
    have hk : f (p + t • v) - f p ≤ t * (f x - f p) := by linarith
    calc t⁻¹ * (f (p + t • v) - f p) ≤ t⁻¹ * (t * (f x - f p)) :=
          mul_le_mul_of_nonneg_left hk (inv_nonneg.2 ht0.le)
      _ = f x - f p := by rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
  linarith

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hH hc hs
  have hgrad : fderiv ℝ w.V (w.φ 0) = 0 := clm_zero_of_single _ (static_grad w hs)
  have hd : DifferentiableAt ℝ w.V (w.φ 0) :=
    (w.V_smooth.differentiable
      (by first | exact two_ne_zero | exact one_le_two | norm_num | simp)) _
  have hmin : ∀ x, w.V (w.φ 0) ≤ w.V x := convex_crit_min hc hd hgrad
  have hle : w.V (w.φ 0) ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    exact hH ⟨w.φ 0, Filter.Eventually.of_forall hmin, hpos⟩
  have hF : ∀ t, 3 * w.Mpl ^ 2 * w.H t ^ 2 = w.V (w.φ 0) := by
    intro t
    have h := w.friedmann t
    have hd0 : ∀ i, deriv (fun s => w.φ s i) t = 0 := by
      intro i
      have hf : (fun s => w.φ s i) = fun _ => w.φ 0 i := by
        funext s; rw [hs s]
      rw [hf]; simp
    simp only [hd0, hs t] at h
    simpa using h
  have hH0 : ∀ t, w.H t = 0 := by
    intro t
    have h1 := hF t
    have hM : 0 < w.Mpl ^ 2 := pow_pos w.Mpl_pos 2
    have h2 : w.H t ^ 2 ≤ 0 := by
      by_contra hc'
      push_neg at hc'
      nlinarith [mul_pos hM hc']
    have h3 : w.H t ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).1 h3
  have hV0 : w.V (w.φ 0) = 0 := by
    have h := hF 0
    rw [hH0 0] at h
    simp at h
    linarith
  refine ⟨hH0, hV0, fun x => ?_⟩
  have := hmin x
  linarith

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨{ n := 0, V := fun _ => 3, V_smooth := contDiff_const, Mpl := 1,
            Mpl_pos := one_pos, φ := fun _ => 0, H := fun _ => 1,
            φ_smooth := contDiff_const, KG := fun _ i => i.elim0,
            friedmann := fun _ => by norm_num [Fin.sum_univ_zero] }, ?_⟩
  intro h
  have := (h (convexOn_const 3 convex_univ) (fun _ => rfl)).1 0
  norm_num at this
