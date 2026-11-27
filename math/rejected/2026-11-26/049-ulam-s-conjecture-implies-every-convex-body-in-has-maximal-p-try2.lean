-- @@ Hyp
/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A convex body: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E3) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- The image of `K` under the rigid motion `x ↦ A x + v`. -/
def rigidCopy (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : Set E3 :=
  (fun x => A x + v) '' K

/-- A packing of `K`: a set of rigid motions (orientation-preserving isometries
plus translations) whose images of `K` have pairwise disjoint interiors. -/
def IsPacking (K : Set E3) (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) : Prop :=
  (∀ p ∈ P, LinearMap.det (p.1.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) ∧
  P.Pairwise (fun p q =>
    Disjoint (interior (rigidCopy K p.1 p.2)) (interior (rigidCopy K q.1 q.2)))

/-- Upper density of a set: the limsup, as `R → ∞`, of the fraction of the ball
of radius `R` around the origin that the set covers. -/
def upperDensity (U : Set E3) : ENNReal :=
  Filter.limsup
    (fun R : ℝ => MeasureTheory.volume (U ∩ Metric.ball (0 : E3) R) /
      MeasureTheory.volume (Metric.ball (0 : E3) R))
    Filter.atTop

/-- The maximal packing density of `K`: the supremum of the upper densities of
all packings by congruent copies of `K`. -/
def packingDensity (K : Set E3) : ENNReal :=
  ⨆ (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (_ : IsPacking K P),
    upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2)

/-- Ulam's packing conjecture: no convex body in ℝ³ has a smaller maximal
packing density than the ball. -/
def Hypothesis : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    packingDensity (Metric.closedBall (0 : E3) 1) ≤ packingDensity K

-- @@ Stmt
/-- Every convex body in three-space has maximal packing density at least one half. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → (1 / 2 : ENNReal) ≤ packingDensity K

-- @@ Proof
open MeasureTheory
open Pointwise
open InnerProductSpace

/-- The standard orthonormal basis of three-space. -/
def bE : OrthonormalBasis (Fin 3) ℝ E3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- The point `2z` of the cubic lattice `2ℤ³`. -/
def latPt (z : Fin 3 → ℤ) : E3 := ∑ j, (2 * (z j : ℝ)) • bE j

/-- The lattice points whose unit ball lies in the ball of radius `S`. -/
def ballIdx (S : ℝ) : Set (Fin 3 → ℤ) := {z | ‖latPt z‖ ≤ S - 1}

/-- The cubic packing of unit balls centred at the points of `2ℤ³`. -/
def cubicPacking : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  Set.range (fun z : Fin 3 → ℤ => (LinearIsometryEquiv.refl ℝ E3, latPt z))

/-- The region covered by the cubic packing. -/
def cubicUnion : Set E3 :=
  ⋃ p ∈ cubicPacking, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2

lemma coord_sum (l : Fin 3 → ℝ) (i : Fin 3) :
    ⟪bE i, ∑ j, l j • bE j⟫_ℝ = l i := by
  first
  | exact bE.orthonormal.inner_right_fintype l i
  | simp [inner_sum, inner_smul_right, orthonormal_iff_ite.1 bE.orthonormal]

lemma norm_comb_le (l : Fin 3 → ℝ) :
    ‖∑ j, l j • bE j‖ ≤ ∑ j, |l j| := by
  calc ‖∑ j, l j • bE j‖ ≤ ∑ j, ‖l j • bE j‖ := norm_sum_le _ _
    _ = ∑ j, |l j| := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [norm_smul, bE.orthonormal.1 j, mul_one, Real.norm_eq_abs]

lemma latPt_sub (z z' : Fin 3 → ℤ) :
    latPt z - latPt z' = ∑ j, (2 * ((z j : ℝ) - z' j)) • bE j := by
  unfold latPt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← sub_smul, mul_sub]

lemma two_le_norm_sub (z z' : Fin 3 → ℤ) (h : z ≠ z') :
    2 ≤ ‖latPt z - latPt z'‖ := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ z' i := Function.ne_iff.mp h
  have hc : ⟪bE i, latPt z - latPt z'⟫_ℝ = 2 * ((z i : ℝ) - z' i) := by
    rw [latPt_sub]
    exact coord_sum (fun j => 2 * ((z j : ℝ) - z' j)) i
  have hz : (1 : ℤ) ≤ |z i - z' i| := Int.one_le_abs (sub_ne_zero.mpr hi)
  have h1 : (1 : ℝ) ≤ |(z i : ℝ) - z' i| := by
    first
    | exact_mod_cast hz
    | (have hcast : ((|z i - z' i| : ℤ) : ℝ) = |(z i : ℝ) - z' i| := by
         rw [Int.cast_abs, Int.cast_sub]
       rw [← hcast]
       exact_mod_cast hz)
  have h2 : |⟪bE i, latPt z - latPt z'⟫_ℝ| ≤ ‖latPt z - latPt z'‖ := by
    have := abs_real_inner_le_norm (bE i) (latPt z - latPt z')
    rwa [bE.orthonormal.1 i, one_mul] at this
  rw [hc, abs_mul, abs_two] at h2
  linarith

lemma cover (y : E3) : ∃ z : Fin 3 → ℤ,
    y - latPt z ∈ (2 : ℝ) • parallelepiped (⇑bE) ∧ ‖y - latPt z‖ ≤ 6 := by
  refine ⟨fun j => ⌊⟪bE j, y⟫_ℝ / 2⌋, ?_⟩
  have hy : ∑ j, ⟪bE j, y⟫_ℝ • bE j = y := by
    first
    | exact bE.sum_repr' y
    | (have h := bE.sum_repr y
       simpa only [OrthonormalBasis.repr_apply_apply] using h)
  have key : y - latPt (fun j => ⌊⟪bE j, y⟫_ℝ / 2⌋) =
      ∑ j, (2 * Int.fract (⟪bE j, y⟫_ℝ / 2)) • bE j := by
    calc y - latPt (fun j => ⌊⟪bE j, y⟫_ℝ / 2⌋)
        = ∑ j, ⟪bE j, y⟫_ℝ • bE j
            - ∑ j, (2 * ((⌊⟪bE j, y⟫_ℝ / 2⌋ : ℤ) : ℝ)) • bE j := by
          rw [hy]; rfl
      _ = ∑ j, (2 * Int.fract (⟪bE j, y⟫_ℝ / 2)) • bE j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← sub_smul]
          congr 1
          first
          | (rw [← Int.self_sub_floor]; ring)
          | (simp only [Int.fract]; ring)
  have hpar : (∑ j, Int.fract (⟪bE j, y⟫_ℝ / 2) • bE j) ∈ parallelepiped (⇑bE) := by
    rw [mem_parallelepiped_iff]
    exact ⟨fun j => Int.fract (⟪bE j, y⟫_ℝ / 2),
      ⟨fun j => Int.fract_nonneg _, fun j => (Int.fract_lt_one _).le⟩, rfl⟩
  have hsm : y - latPt (fun j => ⌊⟪bE j, y⟫_ℝ / 2⌋) =
      (2 : ℝ) • ∑ j, Int.fract (⟪bE j, y⟫_ℝ / 2) • bE j := by
    rw [key, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_smul]
  refine ⟨?_, ?_⟩
  · rw [hsm]
    exact Set.smul_mem_smul_set hpar
  · rw [key]
    calc ‖∑ j, (2 * Int.fract (⟪bE j, y⟫_ℝ / 2)) • bE j‖
        ≤ ∑ j, |2 * Int.fract (⟪bE j, y⟫_ℝ / 2)| := norm_comb_le _
      _ ≤ ∑ _j : Fin 3, (2 : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have h0 := Int.fract_nonneg (⟪bE j, y⟫_ℝ / 2)
          have h1 := Int.fract_lt_one (⟪bE j, y⟫_ℝ / 2)
          rw [abs_of_nonneg (by linarith)]
          linarith
      _ = 6 := by rw [Fin.sum_univ_three]; norm_num

lemma vol_C : volume ((2 : ℝ) • parallelepiped (⇑bE)) = ENNReal.ofReal 8 := by
  rw [Measure.addHaar_smul, OrthonormalBasis.volume_parallelepiped]
  have hf : Module.finrank ℝ E3 = 3 := by
    first
    | exact finrank_euclideanSpace_fin
    | simp
  rw [hf]
  first
  | norm_num
  | (simp; norm_num)

lemma gamma_five_halves : Real.Gamma (3 / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  ring

lemma const_eq :
    Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi) = 4 / 3 * Real.pi := by
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [div_eq_iff (by positivity : (3 / 4 * Real.sqrt Real.pi) ≠ 0)]
  calc Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi := by ring
    _ = Real.pi * Real.sqrt Real.pi := by rw [hsq]
    _ = 4 / 3 * Real.pi * (3 / 4 * Real.sqrt Real.pi) := by ring

lemma vol_ball (x : E3) (r : ℝ) :
    volume (Metric.ball x r) =
      ENNReal.ofReal r ^ 3 * ENNReal.ofReal (4 / 3 * Real.pi) := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  congr 2
  first
  | rw [h3, gamma_five_halves, const_eq]
  | (simp only [Nat.cast_ofNat]; rw [gamma_five_halves, const_eq])
  | (norm_num only [Nat.cast_ofNat]; rw [gamma_five_halves, const_eq])

lemma copy_subset (v : E3) :
    rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) v ⊆
      Metric.closedBall v 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  simpa using hx

lemma ball_subset_copy (v : E3) :
    Metric.ball v 1 ⊆
      rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) v := by
  intro y hy
  refine ⟨y - v, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  · simp

lemma cubic_isPacking : IsPacking (Metric.closedBall (0 : E3) 1) cubicPacking := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact LinearMap.det_id
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ hne
    have hzz : z ≠ z' := by
      rintro rfl
      exact hne rfl
    show Disjoint
      (interior (rigidCopy (Metric.closedBall (0 : E3) 1)
        (LinearIsometryEquiv.refl ℝ E3) (latPt z)))
      (interior (rigidCopy (Metric.closedBall (0 : E3) 1)
        (LinearIsometryEquiv.refl ℝ E3) (latPt z')))
    refine Disjoint.mono (interior_mono (copy_subset (latPt z)))
      (interior_mono (copy_subset (latPt z'))) ?_
    rw [interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero]
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [two_le_norm_sub z z' hzz]

lemma ennreal_cancel {a b c : ENNReal} (h0 : a ≠ 0) (ht : a ≠ ⊤) (h : a * b ≤ a * c) :
    b ≤ c := by
  first
  | exact (ENNReal.mul_le_mul_left h0 ht).1 h
  | exact (ENNReal.mul_le_mul_iff_right h0 ht).1 h
  | (calc b = (a⁻¹ * a) * b := by rw [ENNReal.inv_mul_cancel h0 ht, one_mul]
       _ = a⁻¹ * (a * b) := by rw [mul_assoc]
       _ ≤ a⁻¹ * (a * c) := by gcongr a⁻¹ * ?_
       _ = c := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul])

lemma ball_density_ge (S : ℝ) (hS : 1000 ≤ S) :
    ENNReal.ofReal (1 / 2) ≤
      volume (cubicUnion ∩ Metric.ball (0 : E3) S) / volume (Metric.ball (0 : E3) S) := by
  have hS0 : 0 < S := by linarith
  have hdisj : (ballIdx S).PairwiseDisjoint (fun z => Metric.ball (latPt z) 1) := by
    intro z _ z' _ hzz'
    show Disjoint (Metric.ball (latPt z) 1) (Metric.ball (latPt z') 1)
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [two_le_norm_sub z z' hzz']
  have hballs : volume (⋃ z ∈ ballIdx S, Metric.ball (latPt z) 1) =
      ENNReal.ofReal (4 / 3 * Real.pi) * ∑' _ : ballIdx S, (1 : ENNReal) := by
    rw [measure_biUnion (ballIdx S).to_countable hdisj (fun z _ => measurableSet_ball),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr (fun z => ?_)
    rw [mul_one, vol_ball, ENNReal.ofReal_one, one_pow, one_mul]
  have hsub : (⋃ z ∈ ballIdx S, Metric.ball (latPt z) 1) ⊆
      cubicUnion ∩ Metric.ball (0 : E3) S := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨z, hzA, hxz⟩ := hx
    have hz : ‖latPt z‖ ≤ S - 1 := hzA
    refine ⟨?_, ?_⟩
    · show x ∈ ⋃ p ∈ cubicPacking, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2
      exact Set.mem_biUnion
        (show ((LinearIsometryEquiv.refl ℝ E3, latPt z) : (E3 ≃ₗᵢ[ℝ] E3) × E3) ∈
          cubicPacking from ⟨z, rfl⟩)
        (ball_subset_copy (latPt z) hxz)
    · refine Metric.ball_subset_ball' ?_ hxz
      rw [dist_zero_right]
      linarith
  have ha : ENNReal.ofReal (4 / 3 * Real.pi) * ∑' _ : ballIdx S, (1 : ENNReal) ≤
      volume (cubicUnion ∩ Metric.ball (0 : E3) S) := by
    rw [← hballs]
    exact measure_mono hsub
  have hcover : Metric.ball (0 : E3) (S - 7) ⊆
      ⋃ z ∈ ballIdx S, (fun y => -latPt z + y) ⁻¹' ((2 : ℝ) • parallelepiped (⇑bE)) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    obtain ⟨z, hz1, hz2⟩ := cover y
    refine Set.mem_biUnion (show z ∈ ballIdx S from ?_) ?_
    · show ‖latPt z‖ ≤ S - 1
      have h := norm_sub_le y (y - latPt z)
      rw [sub_sub_cancel] at h
      linarith
    · show -latPt z + y ∈ (2 : ℝ) • parallelepiped (⇑bE)
      rw [neg_add_eq_sub]
      exact hz1
  have hcells : volume (Metric.ball (0 : E3) (S - 7)) ≤
      ENNReal.ofReal 8 * ∑' _ : ballIdx S, (1 : ENNReal) := by
    calc volume (Metric.ball (0 : E3) (S - 7))
        ≤ volume (⋃ z ∈ ballIdx S,
            (fun y => -latPt z + y) ⁻¹' ((2 : ℝ) • parallelepiped (⇑bE))) :=
          measure_mono hcover
      _ ≤ ∑' z : ballIdx S, volume ((fun y => -latPt (z : Fin 3 → ℤ) + y) ⁻¹'
            ((2 : ℝ) • parallelepiped (⇑bE))) := by
          first
          | exact measure_biUnion_le _ (ballIdx S).to_countable _
          | exact measure_biUnion_le (ballIdx S).to_countable _
      _ = ENNReal.ofReal 8 * ∑' _ : ballIdx S, (1 : ENNReal) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr (fun z => ?_)
          rw [mul_one, measure_preimage_add, vol_C]
  have hreal : 8 * (S ^ 3 / 2) ≤ (S - 7) ^ 3 * (4 / 3 * Real.pi) := by
    have h1 : 0.993 * S ≤ S - 7 := by linarith
    have h2 : (0.993 * S) ^ 3 ≤ (S - 7) ^ 3 := by
      have h0 : (0 : ℝ) ≤ 0.993 * S := by linarith
      first
      | exact pow_le_pow_left₀ h0 h1 3
      | exact pow_le_pow_left h0 h1 3
      | nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
    have hpi : (3.14 : ℝ) < Real.pi := by
      first
      | exact Real.pi_gt_d2
      | exact Real.pi_gt_314
      | (have := Real.pi_gt_3141592; linarith)
    have hS3 : 0 ≤ S ^ 3 := by positivity
    have h3 : (0.993 * S) ^ 3 * (4 / 3 * 3.14) ≤ (S - 7) ^ 3 * (4 / 3 * Real.pi) :=
      mul_le_mul h2 (by linarith) (by norm_num) (pow_nonneg (by linarith) 3)
    have h4 : 8 * (S ^ 3 / 2) ≤ (0.993 * S) ^ 3 * (4 / 3 * 3.14) := by
      have e : (0.993 * S) ^ 3 * (4 / 3 * 3.14) = (0.993 ^ 3 * (4 / 3 * 3.14)) * S ^ 3 := by
        ring
      rw [e]
      have hc : (4 : ℝ) ≤ 0.993 ^ 3 * (4 / 3 * 3.14) := by norm_num
      have := mul_le_mul_of_nonneg_right hc hS3
      linarith
    linarith
  have h8 : ENNReal.ofReal 8 * ENNReal.ofReal (S ^ 3 / 2) ≤
      ENNReal.ofReal 8 * ∑' _ : ballIdx S, (1 : ENNReal) := by
    calc ENNReal.ofReal 8 * ENNReal.ofReal (S ^ 3 / 2)
        = ENNReal.ofReal (8 * (S ^ 3 / 2)) :=
          (ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 by norm_num)).symm
      _ ≤ ENNReal.ofReal ((S - 7) ^ 3 * (4 / 3 * Real.pi)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (S - 7) ^ 3 * ENNReal.ofReal (4 / 3 * Real.pi) := by
          rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (S - 7) ^ 3 from pow_nonneg (by linarith) 3),
            ENNReal.ofReal_pow (show (0 : ℝ) ≤ S - 7 by linarith)]
      _ = volume (Metric.ball (0 : E3) (S - 7)) := (vol_ball _ _).symm
      _ ≤ ENNReal.ofReal 8 * ∑' _ : ballIdx S, (1 : ENNReal) := hcells
  have hN : ENNReal.ofReal (S ^ 3 / 2) ≤ ∑' _ : ballIdx S, (1 : ENNReal) :=
    ennreal_cancel (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top h8
  have hball_S : volume (Metric.ball (0 : E3) S) =
      ENNReal.ofReal S ^ 3 * ENNReal.ofReal (4 / 3 * Real.pi) := vol_ball _ _
  have hne0 : volume (Metric.ball (0 : E3) S) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : E3) hS0).ne'
  have hnetop : volume (Metric.ball (0 : E3) S) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)]
  calc ENNReal.ofReal (1 / 2) * volume (Metric.ball (0 : E3) S)
      = ENNReal.ofReal (1 / 2) *
          (ENNReal.ofReal S ^ 3 * ENNReal.ofReal (4 / 3 * Real.pi)) := by
        rw [hball_S]
    _ = ENNReal.ofReal (1 / 2 * S ^ 3) * ENNReal.ofReal (4 / 3 * Real.pi) := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num),
          ENNReal.ofReal_pow hS0.le, mul_assoc]
    _ = ENNReal.ofReal (4 / 3 * Real.pi) * ENNReal.ofReal (S ^ 3 / 2) := by
        rw [show (1 / 2 : ℝ) * S ^ 3 = S ^ 3 / 2 by ring]
        exact mul_comm _ _
    _ ≤ ENNReal.ofReal (4 / 3 * Real.pi) * ∑' _ : ballIdx S, (1 : ENNReal) := by
        first
        | exact mul_le_mul' le_rfl hN
        | gcongr
    _ ≤ volume (cubicUnion ∩ Metric.ball (0 : E3) S) := ha

lemma ball_upperDensity : ENNReal.ofReal (1 / 2) ≤ upperDensity cubicUnion := by
  unfold upperDensity
  have h : ∀ᶠ R in Filter.atTop, ENNReal.ofReal (1 / 2) ≤
      volume (cubicUnion ∩ Metric.ball (0 : E3) R) / volume (Metric.ball (0 : E3) R) :=
    (Filter.eventually_ge_atTop (1000 : ℝ)).mono (fun R hR => ball_density_ge R hR)
  exact Filter.le_limsup_of_frequently_le h.frequently

lemma half_eq : ENNReal.ofReal (1 / 2) = (1 / 2 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

lemma ball_packingDensity_ge :
    (1 / 2 : ENNReal) ≤ packingDensity (Metric.closedBall (0 : E3) 1) := by
  have h := ball_upperDensity
  rw [half_eq] at h
  unfold packingDensity
  exact le_iSup₂_of_le cubicPacking cubic_isPacking h

theorem main : Hypothesis → Result := by
  intro hH K hK
  exact le_trans ball_packingDensity_ge (hH K hK)
