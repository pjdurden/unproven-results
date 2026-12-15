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
/-- The region covered by the copies of `K` listed in `P`. -/
def layer (K : Set E3) (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) : Set E3 :=
  ⋃ p ∈ P, rigidCopy K p.1 p.2

/-- For any `m` convex bodies and any finite point set `F`, there are `m` packings, the
`i`-th by congruent copies of the `i`-th body, which together miss at most
`(13/50)^m * |F|` points of `F`. -/
def Result : Prop :=
  ∀ (m : ℕ) (K : Fin m → Set E3), (∀ i, IsConvexBody (K i)) →
    ∀ F : Finset E3, ∃ P : Fin m → Set ((E3 ≃ₗᵢ[ℝ] E3) × E3),
      (∀ i, IsPacking (K i) (P i)) ∧
      ((((F : Set E3) \ ⋃ i, layer (K i) (P i)).ncard : ℕ) : ℝ)
        ≤ (13 / 50 : ℝ) ^ m * (F.card : ℝ)

-- @@ Proof
open MeasureTheory

/-! ### Volumes of balls -/

theorem finrank_E3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin

theorem volball {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : E3) r)
      = ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : E3) 1) := by
  have h := Measure.addHaar_ball_of_pos (volume : Measure E3) (0 : E3) hr
  rw [finrank_E3] at h
  exact h

/-- Real volume of the unit ball. -/
def beta : ℝ := (volume (Metric.ball (0 : E3) 1)).toReal

theorem ball_ne_top (r : ℝ) : volume (Metric.ball (0 : E3) r) ≠ ⊤ :=
  measure_ball_lt_top.ne

theorem ball_ne_zero {r : ℝ} (hr : 0 < r) : volume (Metric.ball (0 : E3) r) ≠ 0 :=
  (Metric.measure_ball_pos volume (0 : E3) hr).ne'

theorem beta_pos : 0 < beta :=
  ENNReal.toReal_pos (ball_ne_zero one_pos) (ball_ne_top 1)

theorem ballReal {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : E3) r)).toReal = r ^ 3 * beta := by
  rw [volball hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le 3)]
  rfl

theorem volB : volume (Metric.ball (0 : E3) 1) = ENNReal.ofReal (Real.pi * 4 / 3) := by
  have h := EuclideanSpace.volume_ball_fin_three (0 : E3) 1
  first
  | (rw [h, ENNReal.ofReal_one, one_pow, one_mul])
  | (rw [h]; simp)
  | simpa using h

theorem beta_eq : beta = Real.pi * 4 / 3 := by
  unfold beta
  rw [volB, ENNReal.toReal_ofReal]
  have := Real.pi_pos
  positivity

theorem slack {R M : ℝ} (hM : 0 ≤ M) (hR : 30000 * M ≤ R) :
    (R + M) ^ 3 ≤ (100011 / 100000) * R ^ 3 := by
  have hR0 : 0 ≤ R := by linarith
  calc (R + M) ^ 3 ≤ ((30001 / 30000) * R) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
    _ = (30001 / 30000) ^ 3 * R ^ 3 := by ring
    _ ≤ (100011 / 100000) * R ^ 3 :=
        mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hR0 3)

/-! ### The explicit ball packing -/

theorem nsq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Centres of the balls. -/
def cen (z : ℤ × ℤ × ℤ) : E3 :=
  WithLp.toLp 2 ![Real.sqrt 2 * (2 * (z.1 : ℝ) + (z.2.1 : ℝ) + (z.2.2 : ℝ)),
    Real.sqrt 2 * (z.2.1 : ℝ), Real.sqrt 2 * (z.2.2 : ℝ)]

theorem cen0 (z : ℤ × ℤ × ℤ) :
    cen z 0 = Real.sqrt 2 * (2 * (z.1 : ℝ) + (z.2.1 : ℝ) + (z.2.2 : ℝ)) := rfl

theorem cen1 (z : ℤ × ℤ × ℤ) : cen z 1 = Real.sqrt 2 * (z.2.1 : ℝ) := rfl

theorem cen2 (z : ℤ × ℤ × ℤ) : cen z 2 = Real.sqrt 2 * (z.2.2 : ℝ) := rfl

theorem int_sep (a b c : ℤ) (h : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    2 ≤ (2 * a + b + c) ^ 2 + b ^ 2 + c ^ 2 := by
  have h0 := sq_nonneg (2 * a + b + c)
  have h1 := sq_nonneg b
  have h2 := sq_nonneg c
  have hpos : 0 < (2 * a + b + c) ^ 2 + b ^ 2 + c ^ 2 := by
    by_contra hn
    have hn' := not_lt.1 hn
    have ha2 : (2 * a + b + c) ^ 2 = 0 := le_antisymm (by linarith) h0
    have hb2 : b ^ 2 = 0 := le_antisymm (by linarith) h1
    have hc2 : c ^ 2 = 0 := le_antisymm (by linarith) h2
    have ha : 2 * a + b + c = 0 := (pow_eq_zero_iff two_ne_zero).1 ha2
    have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).1 hb2
    have hc : c = 0 := (pow_eq_zero_iff two_ne_zero).1 hc2
    exact h ⟨by omega, hb, hc⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (2 * a + b + c) ^ 2 + b ^ 2 + c ^ 2 = 2 * q :=
    ⟨2 * a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b + 2 * a * c + b * c, by ring⟩
  rw [hq] at hpos ⊢
  omega

theorem sep {z w : ℤ × ℤ × ℤ} (hne : z ≠ w) : 2 ≤ ‖cen z - cen w‖ := by
  have hint : ¬(z.1 - w.1 = 0 ∧ z.2.1 - w.2.1 = 0 ∧ z.2.2 - w.2.2 = 0) := by
    rintro ⟨h1, h2, h3⟩
    exact hne (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  have key := int_sep _ _ _ hint
  have keyR : (2 : ℝ) ≤ (2 * ((z.1 : ℝ) - w.1) + ((z.2.1 : ℝ) - w.2.1)
      + ((z.2.2 : ℝ) - w.2.2)) ^ 2 + ((z.2.1 : ℝ) - w.2.1) ^ 2
      + ((z.2.2 : ℝ) - w.2.2) ^ 2 := by
    exact_mod_cast key
  have e0 : (cen z - cen w) 0 = Real.sqrt 2 * (2 * ((z.1 : ℝ) - w.1)
      + ((z.2.1 : ℝ) - w.2.1) + ((z.2.2 : ℝ) - w.2.2)) := by
    have : (cen z - cen w) 0 = cen z 0 - cen w 0 := rfl
    rw [this, cen0, cen0]; ring
  have e1 : (cen z - cen w) 1 = Real.sqrt 2 * ((z.2.1 : ℝ) - w.2.1) := by
    have : (cen z - cen w) 1 = cen z 1 - cen w 1 := rfl
    rw [this, cen1, cen1]; ring
  have e2 : (cen z - cen w) 2 = Real.sqrt 2 * ((z.2.2 : ℝ) - w.2.2) := by
    have : (cen z - cen w) 2 = cen z 2 - cen w 2 := rfl
    rw [this, cen2, cen2]; ring
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : (4 : ℝ) ≤ ‖cen z - cen w‖ ^ 2 := by
    rw [nsq, e0, e1, e2]
    simp only [mul_pow (Real.sqrt 2), hs]
    linarith
  by_contra hlt
  have hlt' := not_le.1 hlt
  nlinarith [norm_nonneg (cen z - cen w)]

/-- The face-centred cubic packing. -/
def fccP : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  Set.range (fun z : ℤ × ℤ × ℤ => (LinearIsometryEquiv.refl ℝ E3, cen z))

theorem copyball (v : E3) :
    rigidCopy (Metric.closedBall (0 : E3) 1) (LinearIsometryEquiv.refl ℝ E3) v
      = Metric.closedBall v 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    refine mem_closedBall_iff_norm.2 ?_
    show ‖(y + v) - v‖ ≤ 1
    rwa [add_sub_cancel_right]
  · intro hx
    exact ⟨x - v, mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hx),
      sub_add_cancel x v⟩

theorem fcc_packing : IsPacking (Metric.closedBall (0 : E3) 1) fccP := by
  constructor
  · rintro _ ⟨z, rfl⟩
    first
    | exact LinearMap.det_id
    | simp
  · rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hne
    have hzw : z ≠ w := by
      intro h
      subst h
      exact hne rfl
    show Disjoint
      (interior (rigidCopy (Metric.closedBall (0 : E3) 1)
        (LinearIsometryEquiv.refl ℝ E3) (cen z)))
      (interior (rigidCopy (Metric.closedBall (0 : E3) 1)
        (LinearIsometryEquiv.refl ℝ E3) (cen w)))
    rw [copyball, copyball, interior_closedBall _ one_ne_zero,
      interior_closedBall _ one_ne_zero]
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [sep hzw]

/-! ### The box whose translates cover space -/

/-- A box of volume `4 * sqrt 2`. -/
def cell : Set E3 :=
  {p | 0 ≤ p 0 ∧ p 0 < 2 * Real.sqrt 2 ∧ 0 ≤ p 1 ∧ p 1 < Real.sqrt 2 ∧
    0 ≤ p 2 ∧ p 2 < Real.sqrt 2}

theorem ofLp_mp :
    MeasurePreserving (fun p : E3 => (WithLp.ofLp p : Fin 3 → ℝ)) volume volume := by
  first
  | exact PiLp.volume_preserving_ofLp (Fin 3)
  | exact PiLp.volume_preserving_ofLp _
  | exact EuclideanSpace.volume_preserving_ofLp (Fin 3)
  | exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  | exact EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)

theorem volCell : volume cell = ENNReal.ofReal (4 * Real.sqrt 2) := by
  have hD : cell = (fun p : E3 => (WithLp.ofLp p : Fin 3 → ℝ)) ⁻¹'
      (Set.pi Set.univ fun i : Fin 3 => Set.Ico ((fun _ : Fin 3 => (0 : ℝ)) i)
        ((![2 * Real.sqrt 2, Real.sqrt 2, Real.sqrt 2] : Fin 3 → ℝ) i)) := by
    ext p
    rw [Set.mem_preimage, Set.mem_pi]
    constructor
    · rintro ⟨a, b, c, d, e, f⟩ i _
      fin_cases i
      · exact ⟨a, b⟩
      · exact ⟨c, d⟩
      · exact ⟨e, f⟩
    · intro h
      have h0 := h 0 (Set.mem_univ _)
      have h1 := h 1 (Set.mem_univ _)
      have h2 := h 2 (Set.mem_univ _)
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hD, ofLp_mp.measure_preimage
    (MeasurableSet.univ_pi (fun i => measurableSet_Ico)).nullMeasurableSet,
    Real.volume_pi_Ico, Fin.prod_univ_three]
  show ENNReal.ofReal (2 * Real.sqrt 2 - 0) * ENNReal.ofReal (Real.sqrt 2 - 0)
    * ENNReal.ofReal (Real.sqrt 2 - 0) = _
  rw [sub_zero, sub_zero, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  linear_combination (2 * Real.sqrt 2) * hs

theorem cover (p : E3) : ∃ z : ℤ × ℤ × ℤ, p + -cen z ∈ cell := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℤ, (b : ℝ) * Real.sqrt 2 ≤ p 1 ∧
      p 1 < ((b : ℝ) + 1) * Real.sqrt 2 :=
    ⟨⌊p 1 / Real.sqrt 2⌋, (le_div_iff₀ hs).1 (Int.floor_le _),
      (div_lt_iff₀ hs).1 (Int.lt_floor_add_one _)⟩
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℤ, (c : ℝ) * Real.sqrt 2 ≤ p 2 ∧
      p 2 < ((c : ℝ) + 1) * Real.sqrt 2 :=
    ⟨⌊p 2 / Real.sqrt 2⌋, (le_div_iff₀ hs).1 (Int.floor_le _),
      (div_lt_iff₀ hs).1 (Int.lt_floor_add_one _)⟩
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ℤ,
      (2 * (a : ℝ) + b + c) * Real.sqrt 2 ≤ p 0 ∧
      p 0 < (2 * (a : ℝ) + b + c + 2) * Real.sqrt 2 := by
    refine ⟨⌊(p 0 / Real.sqrt 2 - b - c) / 2⌋, ?_, ?_⟩
    · refine (le_div_iff₀ hs).1 ?_
      have := Int.floor_le ((p 0 / Real.sqrt 2 - b - c) / 2)
      linarith
    · refine (div_lt_iff₀ hs).1 ?_
      have := Int.lt_floor_add_one ((p 0 / Real.sqrt 2 - b - c) / 2)
      linarith
  refine ⟨(a, b, c), ?_⟩
  have e0 : (p + -cen (a, b, c)) 0
      = p 0 - (2 * (a : ℝ) + b + c) * Real.sqrt 2 := by
    have : (p + -cen (a, b, c)) 0 = p 0 + -(cen (a, b, c) 0) := rfl
    rw [this, cen0]; ring
  have e1 : (p + -cen (a, b, c)) 1 = p 1 - (b : ℝ) * Real.sqrt 2 := by
    have : (p + -cen (a, b, c)) 1 = p 1 + -(cen (a, b, c) 1) := rfl
    rw [this, cen1]; ring
  have e2 : (p + -cen (a, b, c)) 2 = p 2 - (c : ℝ) * Real.sqrt 2 := by
    have : (p + -cen (a, b, c)) 2 = p 2 + -(cen (a, b, c) 2) := rfl
    rw [this, cen2]; ring
  show 0 ≤ (p + -cen (a, b, c)) 0 ∧ (p + -cen (a, b, c)) 0 < 2 * Real.sqrt 2 ∧
    0 ≤ (p + -cen (a, b, c)) 1 ∧ (p + -cen (a, b, c)) 1 < Real.sqrt 2 ∧
    0 ≤ (p + -cen (a, b, c)) 2 ∧ (p + -cen (a, b, c)) 2 < Real.sqrt 2
  rw [e0, e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem cell_norm {q : E3} (hq : q ∈ cell) : ‖q‖ < 5 := by
  obtain ⟨a, b, c, d, e, f⟩ := hq
  have hs : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h0 : q 0 ^ 2 ≤ 9 := by nlinarith
  have h1 : q 1 ^ 2 ≤ 4 := by nlinarith
  have h2 : q 2 ^ 2 ≤ 4 := by nlinarith
  have hn := nsq q
  by_contra hlt
  have hlt' := not_lt.1 hlt
  nlinarith

/-- Indices of centres well inside the ball of radius `R`. -/
def near (R : ℝ) : Set (ℤ × ℤ × ℤ) := {z | ‖cen z‖ < R - 1}

theorem count (R : ℝ) :
    volume (Metric.ball (0 : E3) 1) * volume (Metric.ball (0 : E3) (R - 6))
      ≤ volume cell * volume
        ((⋃ p ∈ fccP, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2)
          ∩ Metric.ball (0 : E3) R) := by
  have h1 : volume (Metric.ball (0 : E3) (R - 6))
      ≤ ∑' _ : near R, volume cell := by
    calc volume (Metric.ball (0 : E3) (R - 6))
        ≤ volume (⋃ z : near R, (fun p : E3 => p + -cen z.1) ⁻¹' cell) := by
          refine measure_mono ?_
          intro p hp
          have hp' : ‖p‖ < R - 6 := mem_ball_zero_iff.1 hp
          obtain ⟨z, hz⟩ := cover p
          have hz5 := cell_norm hz
          have hzn : ‖cen z‖ < R - 1 := by
            calc ‖cen z‖ = ‖p - (p + -cen z)‖ := by congr 1; abel
              _ ≤ ‖p‖ + ‖p + -cen z‖ := norm_sub_le _ _
              _ < R - 1 := by linarith
          exact Set.mem_iUnion.2 ⟨⟨z, hzn⟩, hz⟩
      _ ≤ ∑' z : near R, volume ((fun p : E3 => p + -cen z.1) ⁻¹' cell) :=
          measure_iUnion_le _
      _ = ∑' _ : near R, volume cell :=
          tsum_congr (fun z => measure_preimage_add_right volume (-cen z.1) cell)
  have h2 : ∑' _ : near R, volume (Metric.ball (0 : E3) 1)
      ≤ volume ((⋃ p ∈ fccP, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2)
          ∩ Metric.ball (0 : E3) R) := by
    calc ∑' _ : near R, volume (Metric.ball (0 : E3) 1)
        = ∑' z : near R, volume (Metric.ball (cen z.1) 1) :=
          tsum_congr (fun z => (Measure.addHaar_ball_center volume (cen z.1) 1).symm)
      _ = volume (⋃ z : near R, Metric.ball (cen z.1) 1) := by
          refine (measure_iUnion ?_ (fun z => measurableSet_ball)).symm
          intro z w hzw
          have hne : z.1 ≠ w.1 := fun h => hzw (Subtype.ext h)
          show Disjoint (Metric.ball (cen z.1) 1) (Metric.ball (cen w.1) 1)
          refine Metric.ball_disjoint_ball ?_
          rw [dist_eq_norm]
          linarith [sep hne]
      _ ≤ _ := by
          refine measure_mono ?_
          intro x hx
          obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hx
          have hzn : ‖cen z.1‖ < R - 1 := z.2
          have hd : ‖x - cen z.1‖ < 1 := mem_ball_iff_norm.1 hz
          constructor
          · refine Set.mem_iUnion₂.2
              ⟨(LinearIsometryEquiv.refl ℝ E3, cen z.1), ⟨z.1, rfl⟩, ?_⟩
            show x ∈ rigidCopy (Metric.closedBall (0 : E3) 1)
              (LinearIsometryEquiv.refl ℝ E3) (cen z.1)
            rw [copyball]
            exact Metric.ball_subset_closedBall hz
          · refine mem_ball_zero_iff.2 ?_
            calc ‖x‖ = ‖(x - cen z.1) + cen z.1‖ := by rw [sub_add_cancel]
              _ ≤ ‖x - cen z.1‖ + ‖cen z.1‖ := norm_add_le _ _
              _ < R := by linarith
  calc volume (Metric.ball (0 : E3) 1) * volume (Metric.ball (0 : E3) (R - 6))
      ≤ volume (Metric.ball (0 : E3) 1) * ∑' _ : near R, volume cell :=
        mul_le_mul' le_rfl h1
    _ = ∑' _ : near R, volume (Metric.ball (0 : E3) 1) * volume cell :=
        ENNReal.tsum_mul_left.symm
    _ = ∑' _ : near R, volume cell * volume (Metric.ball (0 : E3) 1) :=
        tsum_congr (fun _ => mul_comm _ _)
    _ = volume cell * ∑' _ : near R, volume (Metric.ball (0 : E3) 1) :=
        ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl h2

theorem fcc_dens : ENNReal.ofReal (7402 / 10000) ≤
    upperDensity (⋃ p ∈ fccP, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2) := by
  unfold upperDensity
  refine Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
  filter_upwards [Filter.eventually_ge_atTop (200000 : ℝ)] with R hR
  have hc := count R
  generalize (⋃ p ∈ fccP, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2) = U at hc ⊢
  have hRpos : 0 < R := by linarith
  have hR6 : 0 < R - 6 := by linarith
  have hXtop : volume (U ∩ Metric.ball (0 : E3) R) ≠ ⊤ :=
    ne_top_of_le_ne_top (ball_ne_top R) (measure_mono Set.inter_subset_right)
  have hVtop : volume cell ≠ ⊤ := by
    rw [volCell]; exact ENNReal.ofReal_ne_top
  refine (ENNReal.le_div_iff_mul_le (Or.inl (ball_ne_zero hRpos))
    (Or.inl (ball_ne_top R))).2 ?_
  refine (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ball_ne_top R)) hXtop).1 ?_
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hVtop hXtop) hc
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ballReal hR6, volCell,
    ENNReal.toReal_ofReal (by positivity)] at h
  have h' : beta * ((R - 6) ^ 3 * beta)
      ≤ 4 * Real.sqrt 2 * (volume (U ∩ Metric.ball (0 : E3) R)).toReal := h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ballReal hRpos]
  have hs : Real.sqrt 2 < 141422 / 100000 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hb : 4 * Real.sqrt 2 * (7404 / 10000) ≤ beta := by
    rw [beta_eq]
    norm_num at hpi ⊢
    linarith
  have hT : 0 < (R - 6) ^ 3 * beta := mul_pos (pow_pos hR6 3) beta_pos
  have h3 : (7404 / 10000) * ((R - 6) ^ 3 * beta)
      ≤ (volume (U ∩ Metric.ball (0 : E3) R)).toReal := by
    have h4 := mul_le_mul_of_nonneg_right hb hT.le
    have hw : 0 < 4 * Real.sqrt 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hw
    calc 4 * Real.sqrt 2 * ((7404 / 10000) * ((R - 6) ^ 3 * beta))
        = 4 * Real.sqrt 2 * (7404 / 10000) * ((R - 6) ^ 3 * beta) := by ring
      _ ≤ beta * ((R - 6) ^ 3 * beta) := h4
      _ ≤ _ := h'
  have hsl := slack (R := R - 6) (M := 6) (by norm_num) (by linarith)
  rw [sub_add_cancel] at hsl
  have h5 := mul_le_mul_of_nonneg_right hsl beta_pos.le
  have h6 : (100011 / 100000) * (R - 6) ^ 3 * beta
      = (100011 / 100000) * ((R - 6) ^ 3 * beta) := by ring
  rw [h6] at h5
  linarith

/-! ### Averaging over translations -/

open Classical in
theorem average {U : Set E3} (hU : MeasurableSet U)
    (h : ENNReal.ofReal (7401 / 10000) < upperDensity U) (F : Finset E3) :
    ∃ v : E3, (74 / 100 : ℝ) * (F.card : ℝ)
      ≤ ((F.filter (fun x => v + x ∈ U)).card : ℝ) := by
  rcases F.eq_empty_or_nonempty with hF | hne
  · subst hF
    exact ⟨0, by simp⟩
  by_contra hcon
  have hcon' : ∀ v : E3, ((F.filter (fun x => v + x ∈ U)).card : ℝ)
      < (74 / 100 : ℝ) * (F.card : ℝ) :=
    fun v => not_le.1 (fun hv => hcon ⟨v, hv⟩)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ F, ‖x‖ ≤ M :=
    ⟨∑ x ∈ F, ‖x‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _),
      fun x hx => Finset.single_le_sum (f := fun x : E3 => ‖x‖)
        (fun _ _ => norm_nonneg _) hx⟩
  unfold upperDensity at h
  have hfreq := Filter.frequently_lt_of_lt_limsup (h := h)
  obtain ⟨R, hR1, hR2⟩ :=
    (hfreq.and_eventually (Filter.eventually_ge_atTop (30000 * M + 1))).exists
  have hR1' : ENNReal.ofReal (7401 / 10000) <
      volume (U ∩ Metric.ball (0 : E3) R) / volume (Metric.ball (0 : E3) R) := hR1
  have hR2' : 30000 * M + 1 ≤ R := hR2
  have hRpos : 0 < R := by linarith
  have hRM : 0 < R + M := by linarith
  have hx : ∀ x ∈ F, volume (U ∩ Metric.ball (0 : E3) R) ≤
      ∫⁻ v in Metric.ball (0 : E3) (R + M),
        ((fun v : E3 => v + x) ⁻¹' U).indicator (1 : E3 → ENNReal) v := by
    intro x hxF
    have hmeas : MeasurableSet ((fun v : E3 => v + x) ⁻¹' U) :=
      (measurable_add_const x) hU
    rw [lintegral_indicator_one hmeas, Measure.restrict_apply hmeas]
    calc volume (U ∩ Metric.ball (0 : E3) R)
        = volume ((fun v : E3 => v + x) ⁻¹' (U ∩ Metric.ball (0 : E3) R)) :=
          (measure_preimage_add_right volume x _).symm
      _ ≤ _ := by
          refine measure_mono ?_
          rintro v ⟨hv1, hv2⟩
          refine ⟨hv1, ?_⟩
          have a1 : ‖v + x‖ < R := mem_ball_zero_iff.1 hv2
          have a2 := hM x hxF
          refine mem_ball_zero_iff.2 ?_
          calc ‖v‖ = ‖(v + x) - x‖ := by rw [add_sub_cancel_right]
            _ ≤ ‖v + x‖ + ‖x‖ := norm_sub_le _ _
            _ < R + M := by linarith
  have hits : ∀ v : E3,
      ∑ x ∈ F, ((fun v : E3 => v + x) ⁻¹' U).indicator (1 : E3 → ENNReal) v
        = ((F.filter (fun x => v + x ∈ U)).card : ENNReal) := by
    intro v
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hxv : v + x ∈ U
    · have hm : v ∈ (fun v : E3 => v + x) ⁻¹' U := hxv
      rw [Set.indicator_of_mem hm, if_pos hxv]
      simp
    · have hm : v ∉ (fun v : E3 => v + x) ⁻¹' U := hxv
      rw [Set.indicator_of_notMem hm, if_neg hxv]
      simp
  have hsum : (F.card : ENNReal) * volume (U ∩ Metric.ball (0 : E3) R)
      ≤ ENNReal.ofReal ((74 / 100 : ℝ) * (F.card : ℝ))
        * volume (Metric.ball (0 : E3) (R + M)) := by
    calc (F.card : ENNReal) * volume (U ∩ Metric.ball (0 : E3) R)
        = ∑ _x ∈ F, volume (U ∩ Metric.ball (0 : E3) R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, ∫⁻ v in Metric.ball (0 : E3) (R + M),
            ((fun v : E3 => v + x) ⁻¹' U).indicator (1 : E3 → ENNReal) v :=
          Finset.sum_le_sum hx
      _ = ∫⁻ v in Metric.ball (0 : E3) (R + M), ∑ x ∈ F,
            ((fun v : E3 => v + x) ⁻¹' U).indicator (1 : E3 → ENNReal) v := by
          symm
          first
          | exact lintegral_finset_sum F
              (fun x _ => measurable_one.indicator ((measurable_add_const x) hU))
          | exact lintegral_finsetSum F
              (fun x _ => measurable_one.indicator ((measurable_add_const x) hU))
      _ ≤ ∫⁻ _v in Metric.ball (0 : E3) (R + M),
            ENNReal.ofReal ((74 / 100 : ℝ) * (F.card : ℝ)) := by
          refine lintegral_mono (fun v => ?_)
          show ∑ x ∈ F, ((fun v : E3 => v + x) ⁻¹' U).indicator (1 : E3 → ENNReal) v
            ≤ ENNReal.ofReal ((74 / 100 : ℝ) * (F.card : ℝ))
          rw [hits v, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (hcon' v).le
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hXtop : volume (U ∩ Metric.ball (0 : E3) R) ≠ ⊤ :=
    ne_top_of_le_ne_top (ball_ne_top R) (measure_mono Set.inter_subset_right)
  have hN : 0 < (F.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hne)
  have hlow := (ENNReal.le_div_iff_mul_le (Or.inl (ball_ne_zero hRpos))
    (Or.inl (ball_ne_top R))).1 hR1'.le
  have e1 := ENNReal.toReal_mono hXtop hlow
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ballReal hRpos] at e1
  have e2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ball_ne_top (R + M))) hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), ballReal hRM] at e2
  have hsl := slack hM0 (by linarith : 30000 * M ≤ R)
  have hb := beta_pos
  have f1 := mul_le_mul_of_nonneg_left e1 hN.le
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsl hb.le)
    (by positivity : 0 ≤ (74 / 100 : ℝ) * (F.card : ℝ))
  have f3 : 0 < (F.card : ℝ) * (R ^ 3 * beta) :=
    mul_pos hN (mul_pos (pow_pos hRpos 3) hb)
  have g1 : (F.card : ℝ) * (7401 / 10000 * (R ^ 3 * beta))
      = 7401 / 10000 * ((F.card : ℝ) * (R ^ 3 * beta)) := by ring
  have g2 : (74 / 100 : ℝ) * (F.card : ℝ) * (100011 / 100000 * R ^ 3 * beta)
      = (74 / 100 * (100011 / 100000)) * ((F.card : ℝ) * (R ^ 3 * beta)) := by ring
  rw [g1] at f1
  rw [g2] at f2
  have f4 := (f1.trans e2).trans f2
  norm_num at f4
  linarith

/-! ### Packings are countable unions, and can be translated -/

theorem meas {K : Set E3} (hK : IsConvexBody K)
    {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)} (hP : IsPacking K P) :
    MeasurableSet (⋃ p ∈ P, rigidCopy K p.1 p.2) := by
  have hc : P.Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen
      (s := fun p : (E3 ≃ₗᵢ[ℝ] E3) × E3 => interior (rigidCopy K p.1 p.2))
      ?_ (fun _ _ => isOpen_interior) ?_
    · intro p hp q hq hne
      exact hP.2 hp hq hne
    · intro p _
      obtain ⟨y, hy⟩ := hK.2.2
      let e : E3 ≃ₜ E3 := p.1.toHomeomorph.trans (Homeomorph.addRight p.2)
      have he : e '' interior K = interior (e '' K) := e.image_interior K
      have hm : e y ∈ interior (e '' K) := by
        rw [← he]
        exact Set.mem_image_of_mem e hy
      exact ⟨e y, hm⟩
  refine MeasurableSet.biUnion hc (fun p _ => ?_)
  have hcomp : IsCompact (rigidCopy K p.1 p.2) :=
    hK.2.1.image (p.1.continuous.add continuous_const)
  exact hcomp.isClosed.measurableSet

theorem shift (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v w : E3) :
    rigidCopy K A w = (Homeomorph.addLeft v) ⁻¹' (rigidCopy K A (v + w)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    show A y + (v + w) = v + (A y + w)
    abel
  · rintro ⟨y, hy, h⟩
    have h' : A y + (v + w) = v + x := h
    refine ⟨y, hy, ?_⟩
    show A y + w = x
    have h2 : v + (A y + w) = v + x := by
      rw [← h']
      abel
    exact add_left_cancel h2

theorem shift_packing {K : Set E3} {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)}
    (hP : IsPacking K P) (v : E3) :
    IsPacking K {p | (p.1, v + p.2) ∈ P} := by
  constructor
  · intro p hp
    exact hP.1 (p.1, v + p.2) hp
  · intro p hp q hq hne
    have hne' : (p.1, v + p.2) ≠ (q.1, v + q.2) := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact hne (Prod.ext h1 (add_left_cancel h2))
    have hd : Disjoint (interior (rigidCopy K p.1 (v + p.2)))
        (interior (rigidCopy K q.1 (v + q.2))) := hP.2 hp hq hne'
    show Disjoint (interior (rigidCopy K p.1 p.2)) (interior (rigidCopy K q.1 q.2))
    rw [shift K p.1 v p.2, shift K q.1 v q.2, ← Homeomorph.preimage_interior,
      ← Homeomorph.preimage_interior]
    exact hd.preimage _

theorem ncard_finset (F : Finset E3) : (F : Set E3).ncard = F.card := by
  first
  | exact Set.ncard_coe_finset F
  | exact Set.ncard_coe_Finset F
  | simp

open Classical in
theorem one_layer (H : Hypothesis) {K : Set E3} (hK : IsConvexBody K) (F : Finset E3) :
    ∃ P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking K P ∧
      ((((F : Set E3) \ layer K P).ncard : ℕ) : ℝ) ≤ 13 / 50 * (F.card : ℝ) := by
  have hball : ENNReal.ofReal (7402 / 10000)
      ≤ packingDensity (Metric.closedBall (0 : E3) 1) := by
    unfold packingDensity
    exact le_iSup₂_of_le fccP fcc_packing fcc_dens
  have hlt : ENNReal.ofReal (7401 / 10000) < ENNReal.ofReal (7402 / 10000) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have h1 : ENNReal.ofReal (7401 / 10000) < packingDensity K :=
    lt_of_lt_of_le hlt (hball.trans (H K hK))
  unfold packingDensity at h1
  obtain ⟨P, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hP, hd⟩ := lt_iSup_iff.1 h2
  obtain ⟨v, hv⟩ := average (meas hK hP) hd F
  refine ⟨{p | (p.1, v + p.2) ∈ P}, shift_packing hP v, ?_⟩
  have hcard := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset (fun x => v + x ∈ ⋃ p ∈ P, rigidCopy K p.1 p.2) F)
  have hcardR : ((F \ F.filter
      (fun x => v + x ∈ ⋃ p ∈ P, rigidCopy K p.1 p.2)).card : ℝ)
      + ((F.filter (fun x => v + x ∈ ⋃ p ∈ P, rigidCopy K p.1 p.2)).card : ℝ)
      = (F.card : ℝ) := by
    exact_mod_cast hcard
  have hsub : (F : Set E3) \ layer K {p | (p.1, v + p.2) ∈ P} ⊆
      ((F \ F.filter (fun x => v + x ∈ ⋃ p ∈ P, rigidCopy K p.1 p.2) : Finset E3)
        : Set E3) := by
    rintro x ⟨hxF, hx⟩
    refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_coe.1 hxF, ?_⟩)
    intro hmem
    have hxU := (Finset.mem_filter.1 hmem).2
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 hxU
    apply hx
    have hvp : v + (-v + p.2) = p.2 := by abel
    refine Set.mem_iUnion₂.2 ⟨(p.1, -v + p.2), ?_, ?_⟩
    · show (p.1, v + (-v + p.2)) ∈ P
      rw [hvp]
      exact hp
    · show x ∈ rigidCopy K p.1 (-v + p.2)
      rw [shift K p.1 v (-v + p.2), hvp]
      exact hxp
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [ncard_finset] at hle
  have hleR : ((((F : Set E3) \ layer K {p | (p.1, v + p.2) ∈ P}).ncard : ℕ) : ℝ)
      ≤ ((F \ F.filter
        (fun x => v + x ∈ ⋃ p ∈ P, rigidCopy K p.1 p.2)).card : ℝ) :=
    Nat.cast_le.2 hle
  linarith

/-! ### Iterating over the layers -/

theorem main : Hypothesis → Result := by
  intro H m
  induction m with
  | zero =>
    intro K _ F
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    have hle := Set.ncard_le_ncard
      (Set.diff_subset : (F : Set E3) \ (⋃ i : Fin 0, layer (K i) (Fin.elim0 i)) ⊆ F)
      F.finite_toSet
    rw [ncard_finset] at hle
    rw [pow_zero, one_mul]
    exact Nat.cast_le.2 hle
  | succ m ih =>
    intro K hK F
    obtain ⟨P0, hP0, h0⟩ := one_layer H (hK 0) F
    have hfin : ((F : Set E3) \ layer (K 0) P0).Finite :=
      F.finite_toSet.subset Set.diff_subset
    obtain ⟨F', hF'⟩ : ∃ F' : Finset E3, (F' : Set E3) = (F : Set E3) \ layer (K 0) P0 :=
      ⟨hfin.toFinset, hfin.coe_toFinset⟩
    rw [← hF', ncard_finset] at h0
    obtain ⟨P1, hP1, h1⟩ := ih (fun i => K i.succ) (fun i => hK i.succ) F'
    refine ⟨Fin.cons (α := fun _ => Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) P0 P1, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hP0
      · exact hP1 j
    · have hsub : (F : Set E3) \ (⋃ i, layer (K i)
            ((Fin.cons (α := fun _ => Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) P0 P1 :
              Fin (m + 1) → Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) i))
          ⊆ (F' : Set E3) \ ⋃ i, layer (K (Fin.succ i)) (P1 i) := by
        rintro x ⟨hxF, hx⟩
        constructor
        · rw [hF']
          exact ⟨hxF, fun h => hx (Set.mem_iUnion.2 ⟨0, h⟩)⟩
        · intro h
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
          exact hx (Set.mem_iUnion.2 ⟨i.succ, hi⟩)
      have hle := Set.ncard_le_ncard hsub (F'.finite_toSet.subset Set.diff_subset)
      refine (Nat.cast_le.2 hle).trans (h1.trans ?_)
      calc (13 / 50 : ℝ) ^ m * (F'.card : ℝ)
          ≤ (13 / 50 : ℝ) ^ m * (13 / 50 * (F.card : ℝ)) :=
            mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = (13 / 50 : ℝ) ^ (m + 1) * (F.card : ℝ) := by
            rw [pow_succ]
            ring
