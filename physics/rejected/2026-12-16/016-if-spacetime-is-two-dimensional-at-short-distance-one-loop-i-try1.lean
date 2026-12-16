-- @@ Hyp
/-!
Dimensional reduction near the Planck scale (Carlip, arXiv:1705.05417).

"Effective dimension" here means the spectral dimension, which is the
measure Carlip and most of this literature use. Let a test particle diffuse
on spacetime for a diffusion time `σ`, and let `P σ` be the probability that
it has returned to its starting point (the heat-kernel trace). The spectral
dimension is

  d_S(σ) = -2 · d log P / d log σ = -2 σ P'(σ) / P(σ).

On flat `n`-dimensional space `P σ ∝ σ^(-n/2)`, so `d_S = n`. Small `σ`
probes short distances (`σ ≪ ℓ_Planck²`). Large `σ` probes long distances.

The model only assumes the following:
* `P` is a positive, differentiable return probability on diffusion times `σ > 0`;
* at long distances spacetime looks classical and four-dimensional (`d_S → 4` as `σ → ∞`).

The hypothesis, which is not built into `World`, says that the effective
dimension falls to two at short distances: `d_S(σ) → 2` as `σ → 0⁺`.
-/

/-- Spectral dimension from a return probability `P` and its derivative `P'`:
`d_S(σ) = -2 σ P'(σ) / P(σ)`. -/
def specDimOf (P P' : ℝ → ℝ) (σ : ℝ) : ℝ := -2 * σ * P' σ / P σ

/-- A spacetime, described by its diffusion return probability. -/
structure World : Type where
  /-- return probability `P σ` of a random walker after diffusion time `σ` -/
  P : ℝ → ℝ
  /-- its derivative in `σ` -/
  P' : ℝ → ℝ
  /-- return probabilities are positive -/
  P_pos : ∀ σ : ℝ, 0 < σ → 0 < P σ
  /-- `P'` really is the derivative of `P` -/
  P_deriv : ∀ σ : ℝ, 0 < σ → HasDerivAt P (P' σ) σ
  /-- modelling assumption: at long distances spacetime is classical and 4-dimensional -/
  ir_four : Filter.Tendsto (specDimOf P P') Filter.atTop (nhds 4)

/-- The spectral (effective) dimension at diffusion scale `σ`. -/
def specDim (w : World) : ℝ → ℝ := specDimOf w.P w.P'

/-- The claim: near the Planck length (diffusion time `σ → 0⁺`) the effective
dimension of spacetime falls from 4 to 2 (one space and one time dimension). -/
def Hypothesis (w : World) : Prop :=
  Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2)

/-! ### A world with dimensional reduction: `P σ = 1/(σ(1+σ))`, `d_S = 4 - 2/(1+σ)`. -/

def P1 (σ : ℝ) : ℝ := (σ * (1 + σ))⁻¹
def P1' (σ : ℝ) : ℝ := -(1 * (1 + σ) + σ * 1) / (σ * (1 + σ)) ^ 2

lemma P1_eq (σ : ℝ) (hσ : 0 < σ) : specDimOf P1 P1' σ = 4 - 2 / (1 + σ) := by
  have h1 : (1 + σ) ≠ 0 := (by linarith : (0:ℝ) < 1 + σ).ne'
  have h2 : σ ≠ 0 := hσ.ne'
  unfold specDimOf P1 P1'
  first
    | (field_simp; ring)
    | field_simp

lemma P1_deriv (σ : ℝ) (hσ : 0 < σ) : HasDerivAt P1 (P1' σ) σ := by
  have hne : σ * (1 + σ) ≠ 0 := (mul_pos hσ (by linarith)).ne'
  have h1 : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
  have h2 : HasDerivAt (fun y : ℝ => y * (1 + y)) (1 * (1 + σ) + σ * 1) σ :=
    h1.mul (h1.const_add 1)
  have h3 : HasDerivAt (fun y : ℝ => (y * (1 + y))⁻¹)
      (-(1 * (1 + σ) + σ * 1) / (σ * (1 + σ)) ^ 2) σ := h2.inv hne
  exact h3

def w1 : World where
  P := P1
  P' := P1'
  P_pos := fun σ hσ => inv_pos.mpr (mul_pos hσ (by linarith))
  P_deriv := P1_deriv
  ir_four := by
    have hg : Filter.Tendsto (fun σ : ℝ => 1 + σ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (f := fun σ : ℝ => σ)
        (fun σ => le_add_of_nonneg_left zero_le_one) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun σ : ℝ => 2 / (1 + σ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hg
    have h3 : Filter.Tendsto (fun σ : ℝ => 4 - 2 / (1 + σ)) Filter.atTop (nhds (4 - 0)) :=
      tendsto_const_nhds.sub h2
    rw [sub_zero] at h3
    exact h3.congr' ((Filter.eventually_gt_atTop 0).mono fun σ hσ => (P1_eq σ hσ).symm)

theorem sat : ∃ w, Hypothesis w := by
  refine ⟨w1, ?_⟩
  unfold Hypothesis specDim
  have hc : ContinuousAt (fun σ : ℝ => 4 - 2 / (1 + σ)) 0 :=
    continuousAt_const.sub (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by norm_num : (1:ℝ) + 0 ≠ 0))
  have h0 : Filter.Tendsto (fun σ : ℝ => 4 - 2 / (1 + σ)) (nhds 0) (nhds 2) := by
    convert hc.tendsto using 2
    norm_num
  exact (tendsto_nhdsWithin_of_tendsto_nhds h0).congr'
    (eventually_mem_nhdsWithin.mono fun σ hσ => (P1_eq σ hσ).symm)

/-! ### A world that stays 4-dimensional: `P σ = 1/σ²`, `d_S ≡ 4`. -/

def P2 (σ : ℝ) : ℝ := (σ * σ)⁻¹
def P2' (σ : ℝ) : ℝ := -(1 * σ + σ * 1) / (σ * σ) ^ 2

lemma P2_eq (σ : ℝ) (hσ : 0 < σ) : specDimOf P2 P2' σ = 4 := by
  have h2 : σ ≠ 0 := hσ.ne'
  unfold specDimOf P2 P2'
  first
    | (field_simp; ring)
    | field_simp

lemma P2_deriv (σ : ℝ) (hσ : 0 < σ) : HasDerivAt P2 (P2' σ) σ := by
  have hne : σ * σ ≠ 0 := (mul_pos hσ hσ).ne'
  have h1 : HasDerivAt (fun y : ℝ => y) 1 σ := hasDerivAt_id σ
  have h2 : HasDerivAt (fun y : ℝ => y * y) (1 * σ + σ * 1) σ := h1.mul h1
  have h3 : HasDerivAt (fun y : ℝ => (y * y)⁻¹) (-(1 * σ + σ * 1) / (σ * σ) ^ 2) σ :=
    h2.inv hne
  exact h3

def w2 : World where
  P := P2
  P' := P2'
  P_pos := fun σ hσ => inv_pos.mpr (mul_pos hσ hσ)
  P_deriv := P2_deriv
  ir_four := tendsto_const_nhds.congr'
    ((Filter.eventually_gt_atTop 0).mono fun σ hσ => (P2_eq σ hσ).symm)

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨w2, fun h => ?_⟩
  unfold Hypothesis specDim at h
  have h4 : Filter.Tendsto (specDimOf w2.P w2.P') (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun σ hσ => (P2_eq σ hσ).symm)
  have := tendsto_nhds_unique h h4
  norm_num at this

-- @@ Stmt
/-- One-loop integrand with `k + 1` propagators at zero external momentum, in proper-time
form, for a scalar field of squared mass `M` (the constant `1/k!` is dropped). -/
def loopIntegrand (w : World) (M : ℝ) (k : ℕ) (σ : ℝ) : ℝ :=
  σ ^ k * Real.exp (-(M * σ)) * w.P σ

/-- The one-propagator loop (mass shift) with proper times below `ε` cut off. -/
def tadpole (w : World) (M ε : ℝ) : ℝ :=
  ∫ σ in Set.Ioi ε, Real.exp (-(M * σ)) * w.P σ

/-- For every squared mass `M > 0`: all one-loop integrals with two or more propagators
converge without a cutoff; the cut off one-propagator loop is a convergent integral; and
it grows more slowly than every power of the inverse cutoff. -/
def Result (w : World) : Prop :=
  ∀ M : ℝ, 0 < M →
    (∀ n : ℕ, MeasureTheory.IntegrableOn (loopIntegrand w M (n + 1)) (Set.Ioi 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun σ : ℝ => Real.exp (-(M * σ)) * w.P σ) (Set.Ioi ε)) ∧
    (∀ δ : ℝ, 0 < δ →
      Filter.Tendsto (fun ε : ℝ => ε ^ δ * tadpole w M ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))

-- @@ Proof
/-- Short distances: `σ^(1+δ) P σ` is bounded near `0`. -/
lemma near0 (w : World) (h : Hypothesis w) (δ : ℝ) (hδ : 0 < δ) :
    ∃ a C : ℝ, 0 < a ∧ ∀ σ : ℝ, 0 < σ → σ ≤ a → σ ^ (1 + δ) * w.P σ ≤ C := by
  have h' : Filter.Tendsto (specDim w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := h
  have hev : ∀ᶠ σ in nhdsWithin (0:ℝ) (Set.Ioi 0), specDim w σ < 2 + 2 * δ :=
    (tendsto_order.1 h').2 _ (by linarith)
  obtain ⟨b, hb, hsub⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  have hlt : ∀ σ : ℝ, 0 < σ → σ < b → specDim w σ < 2 + 2 * δ := by
    intro σ h0 h1
    have hd : dist σ 0 < b := by
      rw [Real.dist_eq, sub_zero, abs_of_pos h0]
      exact h1
    exact hsub hd h0
  have hder : ∀ σ : ℝ, 0 < σ → HasDerivAt (fun x : ℝ => x ^ (1 + δ) * w.P x)
      ((1 + δ) * σ ^ (1 + δ - 1) * w.P σ + σ ^ (1 + δ) * w.P' σ) σ := by
    intro σ h0
    have hr : HasDerivAt (fun x : ℝ => x ^ (1 + δ)) ((1 + δ) * σ ^ (1 + δ - 1)) σ :=
      Real.hasDerivAt_rpow_const (Or.inl h0.ne')
    exact hr.mul (w.P_deriv σ h0)
  have hnn : ∀ σ : ℝ, 0 < σ → σ < b →
      0 ≤ (1 + δ) * σ ^ (1 + δ - 1) * w.P σ + σ ^ (1 + δ) * w.P' σ := by
    intro σ h0 h1
    have hP := w.P_pos σ h0
    have h2 : -2 * σ * w.P' σ / w.P σ < 2 + 2 * δ := hlt σ h0 h1
    rw [div_lt_iff₀ hP] at h2
    have h3 : σ ^ (1 + δ) = σ * σ ^ (1 + δ - 1) := by
      rw [show 1 + δ - 1 = δ by ring, Real.rpow_add h0, Real.rpow_one]
    have h4 : 0 < σ ^ (1 + δ - 1) := Real.rpow_pos_of_pos h0 _
    have h5 : (1 + δ) * σ ^ (1 + δ - 1) * w.P σ + σ ^ (1 + δ) * w.P' σ
        = σ ^ (1 + δ - 1) * ((1 + δ) * w.P σ + σ * w.P' σ) := by
      rw [h3]
      ring
    rw [h5]
    exact mul_nonneg h4.le (by nlinarith)
  have hmono : MonotoneOn (fun x : ℝ => x ^ (1 + δ) * w.P x) (Set.Ioo 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 b)
    · exact fun x hx => (hder x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo 0 b := interior_subset hx
      exact (hder x hx'.1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo 0 b := interior_subset hx
      rw [(hder x hx'.1).deriv]
      exact hnn x hx'.1 hx'.2
  have hb0 : 0 < b := hb
  refine ⟨b / 2, (b / 2) ^ (1 + δ) * w.P (b / 2), by linarith, fun σ h0 h1 => ?_⟩
  have m1 : σ ∈ Set.Ioo 0 b := ⟨h0, by linarith⟩
  have m2 : b / 2 ∈ Set.Ioo 0 b := ⟨by linarith, by linarith⟩
  exact hmono m1 m2 h1

/-- Long distances: `P` is bounded. -/
lemma far (w : World) : ∃ A C : ℝ, 0 < A ∧ ∀ σ : ℝ, A ≤ σ → w.P σ ≤ C := by
  have hev : ∀ᶠ σ in Filter.atTop, 0 < specDimOf w.P w.P' σ :=
    (tendsto_order.1 w.ir_four).1 0 (by norm_num)
  obtain ⟨A0, hA0⟩ := Filter.eventually_atTop.1 hev
  have hA : 0 < max A0 1 := lt_of_lt_of_le one_pos (le_max_right A0 1)
  have hneg : ∀ σ : ℝ, max A0 1 ≤ σ → w.P' σ ≤ 0 := by
    intro σ hσ
    have h0 : 0 < σ := lt_of_lt_of_le hA hσ
    have hP := w.P_pos σ h0
    have h1 : 0 < -2 * σ * w.P' σ / w.P σ := hA0 σ (le_trans (le_max_left A0 1) hσ)
    rw [lt_div_iff₀ hP] at h1
    by_contra hc
    have hc' : 0 < w.P' σ := not_le.1 hc
    nlinarith [mul_pos h0 hc']
  have hanti : AntitoneOn w.P (Set.Ici (max A0 1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (max A0 1))
    · intro x hx
      have hx' : max A0 1 ≤ x := hx
      exact (w.P_deriv x (lt_of_lt_of_le hA hx')).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ici (max A0 1) := interior_subset hx
      have hx2 : max A0 1 ≤ x := hx'
      exact (w.P_deriv x (lt_of_lt_of_le hA hx2)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ici (max A0 1) := interior_subset hx
      have hx2 : max A0 1 ≤ x := hx'
      rw [(w.P_deriv x (lt_of_lt_of_le hA hx2)).deriv]
      exact hneg x hx2
  refine ⟨max A0 1, w.P (max A0 1), hA, fun σ hσ => ?_⟩
  have m1 : max A0 1 ∈ Set.Ici (max A0 1) := le_refl (max A0 1)
  have m2 : σ ∈ Set.Ici (max A0 1) := hσ
  exact hanti m1 m2 hσ

/-- A bound on `P` valid at every scale. -/
lemma glob (w : World) (h : Hypothesis w) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 0 < σ → w.P σ ≤ K * (σ ^ (-(1 + δ)) + 1) := by
  obtain ⟨a, C1, ha, h1⟩ := near0 w h δ hδ
  obtain ⟨A, C3, hA, h3⟩ := far w
  have hc : ContinuousOn w.P (Set.Icc a A) := fun x hx =>
    (w.P_deriv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  obtain ⟨C2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨K, hK0, k1, k2, k3⟩ : ∃ K : ℝ, 0 ≤ K ∧ C1 ≤ K ∧ C2 ≤ K ∧ C3 ≤ K := by
    have a1 := abs_nonneg C1
    have a2 := abs_nonneg C2
    have a3 := abs_nonneg C3
    have b1 := le_abs_self C1
    have b2 := le_abs_self C2
    have b3 := le_abs_self C3
    exact ⟨|C1| + |C2| + |C3|, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨K, hK0, fun σ h0 => ?_⟩
  have hv : 0 < σ ^ (-(1 + δ)) := Real.rpow_pos_of_pos h0 _
  have hKv : 0 ≤ K * σ ^ (-(1 + δ)) := mul_nonneg hK0 hv.le
  rcases le_total σ a with c | c
  · have hu : 0 < σ ^ (1 + δ) := Real.rpow_pos_of_pos h0 _
    have e : σ ^ (-(1 + δ)) = (σ ^ (1 + δ))⁻¹ := Real.rpow_neg h0.le _
    have p : w.P σ ≤ σ ^ (-(1 + δ)) * C1 := by
      have q := mul_le_mul_of_nonneg_left (h1 σ h0 c) (inv_pos.2 hu).le
      rw [inv_mul_cancel_left₀ hu.ne'] at q
      rw [e]
      exact q
    have q2 := mul_le_mul_of_nonneg_left k1 hv.le
    nlinarith
  · rcases le_total σ A with c' | c'
    · have p : w.P σ ≤ C2 := le_trans (Real.le_norm_self _) (h2 σ ⟨c, c'⟩)
      nlinarith
    · have p : w.P σ ≤ C3 := h3 σ c'
      nlinarith

/-- Gamma integrals converge. -/
lemma gam (r M : ℝ) (hr : -1 < r) (hM : 0 < M) :
    MeasureTheory.IntegrableOn (fun σ : ℝ => σ ^ r * Real.exp (-(M * σ))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r) (b := M)
    hr (by norm_num) hM
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

lemma cont_expP (w : World) (M x : ℝ) (hx : 0 < x) :
    ContinuousAt (fun σ : ℝ => Real.exp (-(M * σ)) * w.P σ) x := by
  have hE : Continuous (fun σ : ℝ => Real.exp (-(M * σ))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  exact hE.continuousAt.mul (w.P_deriv x hx).continuousAt

/-- Every positive extra power of proper time makes the loop integral converge. -/
lemma master (w : World) (h : Hypothesis w) (M : ℝ) (hM : 0 < M) (s : ℝ) (hs : 0 < s) :
    MeasureTheory.IntegrableOn
      (fun σ : ℝ => σ ^ s * (Real.exp (-(M * σ)) * w.P σ)) (Set.Ioi 0) := by
  obtain ⟨K, hK, hbd⟩ := glob w h (s / 2) (by linarith)
  have g1 := gam (s + -(1 + s / 2)) M (by linarith) hM
  have g2 := gam s M (by linarith) hM
  have hg : MeasureTheory.Integrable
      (fun σ : ℝ => K * (σ ^ (s + -(1 + s / 2)) * Real.exp (-(M * σ))
        + σ ^ s * Real.exp (-(M * σ))))
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0:ℝ))) :=
    (MeasureTheory.Integrable.add g1 g2).const_mul K
  refine MeasureTheory.Integrable.mono' hg ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    have hr : HasDerivAt (fun y : ℝ => y ^ s) (s * x ^ (s - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    exact (hr.continuousAt.mul (cont_expP w M x hx0)).continuousWithinAt
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx
    have hP := w.P_pos x hx0
    have hxs : 0 < x ^ s := Real.rpow_pos_of_pos hx0 s
    have hE := Real.exp_pos (-(M * x))
    have hadd : x ^ (s + -(1 + s / 2)) = x ^ s * x ^ (-(1 + s / 2)) :=
      Real.rpow_add hx0 _ _
    have hnn : 0 ≤ x ^ s * (Real.exp (-(M * x)) * w.P x) :=
      (mul_pos hxs (mul_pos hE hP)).le
    show ‖x ^ s * (Real.exp (-(M * x)) * w.P x)‖
      ≤ K * (x ^ (s + -(1 + s / 2)) * Real.exp (-(M * x)) + x ^ s * Real.exp (-(M * x)))
    rw [Real.norm_of_nonneg hnn, hadd]
    calc x ^ s * (Real.exp (-(M * x)) * w.P x)
        = x ^ s * Real.exp (-(M * x)) * w.P x := by ring
      _ ≤ x ^ s * Real.exp (-(M * x)) * (K * (x ^ (-(1 + s / 2)) + 1)) :=
          mul_le_mul_of_nonneg_left (hbd x hx0) (mul_pos hxs hE).le
      _ = K * (x ^ s * x ^ (-(1 + s / 2)) * Real.exp (-(M * x))
            + x ^ s * Real.exp (-(M * x))) := by ring

/-- Comparison of the cut off tadpole with a convergent integral. -/
lemma tad (w : World) (h : Hypothesis w) (M : ℝ) (hM : 0 < M) (s : ℝ) (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) :
    MeasureTheory.IntegrableOn (fun σ : ℝ => Real.exp (-(M * σ)) * w.P σ) (Set.Ioi ε) ∧
    ε ^ s * (∫ σ in Set.Ioi ε, Real.exp (-(M * σ)) * w.P σ)
      ≤ ∫ σ in Set.Ioi (0:ℝ), σ ^ s * (Real.exp (-(M * σ)) * w.P σ) := by
  have hm := master w h M hM s hs
  have hsub : Set.Ioi ε ⊆ Set.Ioi (0:ℝ) := Set.Ioi_subset_Ioi hε.le
  have hmε := hm.mono_set hsub
  have hes : 0 < ε ^ s := Real.rpow_pos_of_pos hε s
  have hpos : ∀ x : ℝ, 0 < x → 0 < Real.exp (-(M * x)) * w.P x := fun x hx =>
    mul_pos (Real.exp_pos _) (w.P_pos x hx)
  have hle : ∀ x ∈ Set.Ioi ε, ε ^ s * (Real.exp (-(M * x)) * w.P x)
      ≤ x ^ s * (Real.exp (-(M * x)) * w.P x) := by
    intro x hx
    have hx1 : ε < x := hx
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hε.le hx1.le hs.le)
      (hpos x (hε.trans hx1)).le
  have hint : MeasureTheory.IntegrableOn
      (fun σ : ℝ => ε ^ s * (Real.exp (-(M * σ)) * w.P σ)) (Set.Ioi ε) := by
    refine MeasureTheory.Integrable.mono' hmε ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      have hx1 : ε < x := hx
      exact (continuousAt_const.mul
        (cont_expP w M x (hε.trans hx1))).continuousWithinAt
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
        (Filter.Eventually.of_forall fun x hx => ?_)
      have hx1 : ε < x := hx
      have hnn : 0 ≤ ε ^ s * (Real.exp (-(M * x)) * w.P x) :=
        (mul_pos hes (hpos x (hε.trans hx1))).le
      show ‖ε ^ s * (Real.exp (-(M * x)) * w.P x)‖
        ≤ x ^ s * (Real.exp (-(M * x)) * w.P x)
      rw [Real.norm_of_nonneg hnn]
      exact hle x hx
  have h3 : MeasureTheory.IntegrableOn
      (fun σ : ℝ => (ε ^ s)⁻¹ * (ε ^ s * (Real.exp (-(M * σ)) * w.P σ))) (Set.Ioi ε) :=
    MeasureTheory.Integrable.const_mul hint _
  refine ⟨h3.congr_fun (fun x _ => inv_mul_cancel_left₀ hes.ne' _) measurableSet_Ioi, ?_⟩
  have hn : Filter.Eventually
      (fun x : ℝ => (0:ℝ) ≤ x ^ s * (Real.exp (-(M * x)) * w.P x))
      (MeasureTheory.ae
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0:ℝ)))) := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx
    exact (mul_pos (Real.rpow_pos_of_pos hx0 s) (hpos x hx0)).le
  have hlast : (∫ σ in Set.Ioi ε, σ ^ s * (Real.exp (-(M * σ)) * w.P σ))
      ≤ ∫ σ in Set.Ioi (0:ℝ), σ ^ s * (Real.exp (-(M * σ)) * w.P σ) := by
    first
      | exact MeasureTheory.integral_mono_measure
          (MeasureTheory.Measure.restrict_mono hsub le_rfl) hn hm
      | exact MeasureTheory.setIntegral_mono_set hm hn
          (Filter.Eventually.of_forall fun _ hx => hsub hx)
      | (have hU : Set.Ioc (0:ℝ) ε ∪ Set.Ioi ε = Set.Ioi 0 :=
           Set.Ioc_union_Ioi_eq_Ioi hε.le
         have hd : Disjoint (Set.Ioc (0:ℝ) ε) (Set.Ioi ε) :=
           Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx'
         have hm1 := hm.mono_set (fun x (hx : x ∈ Set.Ioc (0:ℝ) ε) => hx.1)
         rw [← hU, MeasureTheory.setIntegral_union hd measurableSet_Ioi hm1 hmε]
         exact le_add_of_nonneg_left
           (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x hx =>
             (mul_pos (Real.rpow_pos_of_pos hx.1 s) (hpos x hx.1)).le))
  calc ε ^ s * (∫ σ in Set.Ioi ε, Real.exp (-(M * σ)) * w.P σ)
      = ∫ σ in Set.Ioi ε, ε ^ s * (Real.exp (-(M * σ)) * w.P σ) :=
        (MeasureTheory.integral_const_mul _ _).symm
    _ ≤ ∫ σ in Set.Ioi ε, σ ^ s * (Real.exp (-(M * σ)) * w.P σ) :=
        MeasureTheory.setIntegral_mono_on hint hmε measurableSet_Ioi hle
    _ ≤ ∫ σ in Set.Ioi (0:ℝ), σ ^ s * (Real.exp (-(M * σ)) * w.P σ) := hlast

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w h
  unfold Result
  intro M hM
  refine ⟨fun n => ?_, fun ε hε => (tad w h M hM 1 one_pos ε hε).1, fun δ hδ => ?_⟩
  · have hs : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
    have hm := master w h M hM ((n + 1 : ℕ) : ℝ) hs
    refine hm.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show x ^ ((n + 1 : ℕ) : ℝ) * (Real.exp (-(M * x)) * w.P x)
      = x ^ (n + 1) * Real.exp (-(M * x)) * w.P x
    rw [Real.rpow_natCast, mul_assoc]
  · have hδ2 : 0 < δ / 2 := by linarith
    have hc : ContinuousAt (fun ε : ℝ => ε ^ (δ / 2)) 0 :=
      Real.continuousAt_rpow_const 0 (δ / 2) (Or.inr hδ2.le)
    have h0 : Filter.Tendsto (fun ε : ℝ => ε ^ (δ / 2)) (nhds 0) (nhds 0) := by
      have h1 : Filter.Tendsto (fun ε : ℝ => ε ^ (δ / 2)) (nhds 0)
          (nhds ((0:ℝ) ^ (δ / 2))) := hc
      rw [Real.zero_rpow hδ2.ne'] at h1
      exact h1
    have h2 : Filter.Tendsto (fun ε : ℝ => ε ^ (δ / 2) *
        ∫ σ in Set.Ioi (0:ℝ), σ ^ (δ / 2) * (Real.exp (-(M * σ)) * w.P σ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h3 := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) h0).mul_const
        (∫ σ in Set.Ioi (0:ℝ), σ ^ (δ / 2) * (Real.exp (-(M * σ)) * w.P σ))
      rw [zero_mul] at h3
      exact h3
    refine squeeze_zero' ?_ ?_ h2
    · refine eventually_mem_nhdsWithin.mono fun ε hε => ?_
      have hε0 : 0 < ε := hε
      refine mul_nonneg (Real.rpow_pos_of_pos hε0 δ).le ?_
      unfold tadpole
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_)
      have hx1 : ε < x := hx
      exact (mul_pos (Real.exp_pos _) (w.P_pos x (hε0.trans hx1))).le
    · refine eventually_mem_nhdsWithin.mono fun ε hε => ?_
      have hε0 : 0 < ε := hε
      have hsplit : ε ^ δ = ε ^ (δ / 2) * ε ^ (δ / 2) := by
        rw [← Real.rpow_add hε0, add_halves]
      have ht := (tad w h M hM (δ / 2) hδ2 ε hε0).2
      show ε ^ δ * tadpole w M ε ≤ ε ^ (δ / 2) *
        ∫ σ in Set.Ioi (0:ℝ), σ ^ (δ / 2) * (Real.exp (-(M * σ)) * w.P σ)
      unfold tadpole
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (Real.rpow_pos_of_pos hε0 _).le

/-- The logarithmic divergence at `0`. -/
lemma noInv : ¬ MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 1) := by
  intro h
  have h1 : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h
  rcases intervalIntegrable_inv_iff.1 h1 with h2 | h2
  · exact zero_ne_one h2
  · exact h2 Set.left_mem_uIcc

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w2, fun hR => ?_⟩
  unfold Result at hR
  have h1 : MeasureTheory.IntegrableOn
      (fun σ : ℝ => σ ^ (0 + 1) * Real.exp (-(1 * σ)) * P2 σ) (Set.Ioi 0) :=
    (hR 1 one_pos).1 0
  have h2 : MeasureTheory.IntegrableOn
      (fun σ : ℝ => σ ^ (0 + 1) * Real.exp (-(1 * σ)) * P2 σ) (Set.Ioc 0 1) :=
    h1.mono_set (fun x hx => hx.1)
  have h3 : MeasureTheory.Integrable
      (fun x : ℝ => Real.exp 1 * (x ^ (0 + 1) * Real.exp (-(1 * x)) * P2 x))
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (0:ℝ) 1)) :=
    MeasureTheory.Integrable.const_mul h2 _
  apply noInv
  refine MeasureTheory.Integrable.mono' h3 ?_ ?_
  · exact measurable_inv.aestronglyMeasurable
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hi : 0 < x⁻¹ := inv_pos.2 hx0
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
    have hP : P2 x = x⁻¹ * x⁻¹ := by
      unfold P2
      rw [mul_inv]
    have e : x ^ (0 + 1) * Real.exp (-(1 * x)) * P2 x = x⁻¹ * Real.exp (-(1 * x)) := by
      rw [hP]
      calc x ^ (0 + 1) * Real.exp (-(1 * x)) * (x⁻¹ * x⁻¹)
          = (x * x⁻¹) * (x⁻¹ * Real.exp (-(1 * x))) := by
            rw [zero_add, pow_one]
            generalize x⁻¹ = y
            ring
        _ = x⁻¹ * Real.exp (-(1 * x)) := by rw [hxx, one_mul]
    have hone : 1 ≤ Real.exp 1 * Real.exp (-(1 * x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    show ‖x⁻¹‖ ≤ Real.exp 1 * (x ^ (0 + 1) * Real.exp (-(1 * x)) * P2 x)
    rw [e, Real.norm_of_nonneg hi.le]
    have hfin := mul_le_mul_of_nonneg_left hone hi.le
    calc x⁻¹ = x⁻¹ * 1 := (mul_one _).symm
      _ ≤ x⁻¹ * (Real.exp 1 * Real.exp (-(1 * x))) := hfin
      _ = Real.exp 1 * (x⁻¹ * Real.exp (-(1 * x))) := mul_left_comm _ _ _
