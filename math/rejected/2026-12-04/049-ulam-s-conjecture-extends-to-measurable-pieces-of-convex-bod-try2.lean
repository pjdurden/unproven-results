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
/-- Every measurable piece `L` of a convex body `K` in three-space packs by congruent copies
with density at least the ball's maximal packing density times `vol L / vol K`
(stated without division). -/
def Result : Prop :=
  ∀ K L : Set E3, IsConvexBody K → L ⊆ K → MeasurableSet L →
    packingDensity (Metric.closedBall (0 : E3) 1) * MeasureTheory.volume L ≤
      packingDensity L * MeasureTheory.volume K

-- @@ Proof
open MeasureTheory Metric

lemma mulR {a b : ENNReal} (h : a ≤ b) (c : ENNReal) : a * c ≤ b * c := by
  first
  | exact mul_le_mul_right' h c
  | gcongr

lemma mulL {a b : ENNReal} (h : a ≤ b) (c : ENNReal) : c * a ≤ c * b := by
  first
  | exact mul_le_mul_left' h c
  | gcongr

lemma mul2 {a b c d : ENNReal} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  first
  | exact mul_le_mul' h1 h2
  | gcongr

lemma copy_mono {K L : Set E3} (hLK : L ⊆ K) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    rigidCopy L A v ⊆ rigidCopy K A v := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, hLK hx, rfl⟩

lemma rigidCopy_eq_preimage (S : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    rigidCopy S A v = (fun y => A.symm (y - v)) ⁻¹' S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show A.symm (A x + v - v) ∈ S
    rw [add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
    exact hx
  · intro hy
    refine ⟨A.symm (y - v), hy, ?_⟩
    show A (A.symm (y - v)) + v = y
    rw [LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]

lemma copy_measurable {S : Set E3} (hS : MeasurableSet S) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    MeasurableSet (rigidCopy S A v) := by
  rw [rigidCopy_eq_preimage]
  have hc : Continuous (fun y : E3 => A.symm (y - v)) := by
    first
    | fun_prop
    | exact A.symm.continuous.comp (continuous_id.sub continuous_const)
  exact hc.measurable hS

lemma vol_rigidCopy (S : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3)
    (hA : LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) :
    volume (rigidCopy S A v) = volume S := by
  have h1 : rigidCopy S A v =
      (fun x => x + v) '' ((A.toLinearEquiv : E3 →ₗ[ℝ] E3) '' S) := by
    unfold rigidCopy
    rw [Set.image_image]
    first
    | rfl
    | (ext y; simp)
  rw [h1, Set.image_add_right, measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_image_linearMap, hA]
  simp

lemma copy_convex {S : Set E3} (hS : Convex ℝ S) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    Convex ℝ (rigidCopy S A v) := by
  unfold rigidCopy
  intro x hx y hy a b ha hb hab
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  refine ⟨a • x' + b • y', hS hx' hy' ha hb hab, ?_⟩
  show A (a • x' + b • y') + v = a • (A x' + v) + b • (A y' + v)
  calc A (a • x' + b • y') + v = a • A x' + b • A y' + (a + b) • v := by
        first
        | rw [hab, one_smul, map_add, map_smul, map_smul]
        | simp [hab]
    _ = a • (A x' + v) + b • (A y' + v) := by
        rw [add_smul, smul_add, smul_add]; abel

lemma frontier_null {S : Set E3} (hS : Convex ℝ S) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    volume (frontier (rigidCopy S A v)) = 0 := by
  first
  | exact (copy_convex hS A v).addHaar_frontier volume
  | exact Convex.addHaar_frontier volume (copy_convex hS A v)
  | exact (copy_convex hS A v).addHaar_frontier

lemma packing_mono {K L : Set E3} (hLK : L ⊆ K) {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)}
    (hP : IsPacking K P) : IsPacking L P :=
  And.intro hP.1 (fun p hp q hq hpq =>
    Disjoint.mono (interior_mono (copy_mono hLK p.1 p.2))
      (interior_mono (copy_mono hLK q.1 q.2)) (hP.2 hp hq hpq))

lemma packing_countable {K : Set E3} (hK : (interior K).Nonempty)
    {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)} (hP : IsPacking K P) : P.Countable := by
  have hne : ∀ p ∈ P, (interior (rigidCopy K p.1 p.2)).Nonempty := by
    intro p _
    obtain ⟨x0, hx0⟩ := hK
    have hcont : Continuous (fun y : E3 => p.1.symm (y - p.2)) := by
      first
      | fun_prop
      | exact p.1.symm.continuous.comp (continuous_id.sub continuous_const)
    have hopen : IsOpen ((fun y : E3 => p.1.symm (y - p.2)) ⁻¹' interior K) :=
      isOpen_interior.preimage hcont
    have hmem : p.1 x0 + p.2 ∈ (fun y : E3 => p.1.symm (y - p.2)) ⁻¹' interior K := by
      show p.1.symm (p.1 x0 + p.2 - p.2) ∈ interior K
      rw [add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
      exact hx0
    refine ⟨p.1 x0 + p.2, ?_⟩
    rw [rigidCopy_eq_preimage]
    exact interior_mono (Set.preimage_mono interior_subset)
      (mem_interior_iff_mem_nhds.2 (hopen.mem_nhds hmem))
  exact Set.PairwiseDisjoint.countable_of_isOpen
    (s := fun p : (E3 ≃ₗᵢ[ℝ] E3) × E3 => interior (rigidCopy K p.1 p.2))
    hP.2 (fun p _ => isOpen_interior) hne

def nearCopies (K : Set E3) (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (R : ℝ) :
    Set ((E3 ≃ₗᵢ[ℝ] E3) × E3) :=
  {p | p ∈ P ∧ (rigidCopy K p.1 p.2 ∩ ball 0 R).Nonempty}

lemma mem_nearCopies {K : Set E3} {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)} {R : ℝ}
    {p : (E3 ≃ₗᵢ[ℝ] E3) × E3} :
    p ∈ nearCopies K P R ↔ p ∈ P ∧ (rigidCopy K p.1 p.2 ∩ ball 0 R).Nonempty := Iff.rfl

lemma stepA {K L : Set E3} (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty)
    (hLK : L ⊆ K) (hL : MeasurableSet L) {D : ℝ} (hD : K ⊆ closedBall 0 D)
    {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)} (hP : IsPacking K P) (R : ℝ) :
    volume ((⋃ p ∈ P, rigidCopy K p.1 p.2) ∩ ball 0 R) * volume L ≤
      volume ((⋃ p ∈ P, rigidCopy L p.1 p.2) ∩ ball 0 (R + 2 * D)) * volume K := by
  have hQP : nearCopies K P R ⊆ P := fun p hp => (mem_nearCopies.1 hp).1
  have hQc : (nearCopies K P R).Countable := (packing_countable hKint hP).mono hQP
  have hsub1 : (⋃ p ∈ P, rigidCopy K p.1 p.2) ∩ ball 0 R ⊆
      ⋃ p ∈ nearCopies K P R, rigidCopy K p.1 p.2 := by
    rintro y ⟨hyU, hyB⟩
    rw [Set.mem_iUnion₂] at hyU
    obtain ⟨p, hp, hy⟩ := hyU
    exact Set.mem_iUnion₂.2 ⟨p, mem_nearCopies.2 ⟨hp, y, hy, hyB⟩, hy⟩
  have hsub3 : ⋃ p ∈ nearCopies K P R, rigidCopy L p.1 p.2 ⊆
      (⋃ p ∈ P, rigidCopy L p.1 p.2) ∩ ball 0 (R + 2 * D) := by
    intro y hy
    rw [Set.mem_iUnion₂] at hy
    obtain ⟨p, hpQ, hyp⟩ := hy
    obtain ⟨hpP, z, hzK, hzB⟩ := mem_nearCopies.1 hpQ
    refine ⟨Set.mem_iUnion₂.2 ⟨p, hpP, hyp⟩, ?_⟩
    have hyp' : y ∈ (fun x => p.1 x + p.2) '' L := hyp
    have hzK' : z ∈ (fun x => p.1 x + p.2) '' K := hzK
    obtain ⟨x, hxL, rfl⟩ := hyp'
    obtain ⟨w, hwK, rfl⟩ := hzK'
    have hx : ‖x‖ ≤ D := by
      have := hD (hLK hxL)
      rwa [mem_closedBall, dist_zero_right] at this
    have hw : ‖w‖ ≤ D := by
      have := hD hwK
      rwa [mem_closedBall, dist_zero_right] at this
    have hz : ‖p.1 w + p.2‖ < R := by
      have := hzB
      rwa [mem_ball, dist_zero_right] at this
    rw [mem_ball, dist_zero_right]
    have e : p.1 x + p.2 = (p.1 w + p.2) + p.1 (x - w) := by
      rw [map_sub]; abel
    have hn : ‖p.1 (x - w)‖ = ‖x - w‖ := LinearIsometryEquiv.norm_map _ _
    calc ‖p.1 x + p.2‖ = ‖(p.1 w + p.2) + p.1 (x - w)‖ := by rw [← e]
      _ ≤ ‖p.1 w + p.2‖ + ‖p.1 (x - w)‖ := norm_add_le _ _
      _ < R + 2 * D := by rw [hn]; linarith [norm_sub_le x w]
  have h1 : volume ((⋃ p ∈ P, rigidCopy K p.1 p.2) ∩ ball 0 R) ≤
      ∑' p : nearCopies K P R, volume K := by
    calc volume ((⋃ p ∈ P, rigidCopy K p.1 p.2) ∩ ball 0 R)
        ≤ volume (⋃ p ∈ nearCopies K P R, rigidCopy K p.1 p.2) := measure_mono hsub1
      _ ≤ ∑' p : nearCopies K P R, volume (rigidCopy K (p : (E3 ≃ₗᵢ[ℝ] E3) × E3).1
            (p : (E3 ≃ₗᵢ[ℝ] E3) × E3).2) := by
          first
          | exact measure_biUnion_le volume hQc (fun p => rigidCopy K p.1 p.2)
          | exact measure_biUnion_le hQc (fun p => rigidCopy K p.1 p.2)
      _ = ∑' p : nearCopies K P R, volume K :=
          tsum_congr fun p => vol_rigidCopy K _ _ (hP.1 _ (hQP p.2))
  have hd : (nearCopies K P R).Pairwise
      (Function.onFun (AEDisjoint volume)
        (fun p : (E3 ≃ₗᵢ[ℝ] E3) × E3 => rigidCopy L p.1 p.2)) := by
    intro p hp q hq hpq
    have hdisj := hP.2 (hQP hp) (hQP hq) hpq
    show volume (rigidCopy L p.1 p.2 ∩ rigidCopy L q.1 q.2) = 0
    refine measure_mono_null ?_
      (measure_union_null (frontier_null hKconv p.1 p.2) (frontier_null hKconv q.1 q.2))
    rintro y ⟨hyp, hyq⟩
    have hyp' : y ∈ rigidCopy K p.1 p.2 := copy_mono hLK p.1 p.2 hyp
    have hyq' : y ∈ rigidCopy K q.1 q.2 := copy_mono hLK q.1 q.2 hyq
    rw [Set.mem_union]
    by_cases h : y ∈ interior (rigidCopy K p.1 p.2)
    · right
      rw [← closure_diff_interior]
      exact Set.mem_diff_of_mem (subset_closure hyq')
        (fun h' => Set.disjoint_left.1 hdisj h h')
    · left
      rw [← closure_diff_interior]
      exact Set.mem_diff_of_mem (subset_closure hyp') h
  have hm : ∀ p ∈ nearCopies K P R, NullMeasurableSet (rigidCopy L p.1 p.2) volume :=
    fun p _ => (copy_measurable hL p.1 p.2).nullMeasurableSet
  have h2 : volume (⋃ p ∈ nearCopies K P R, rigidCopy L p.1 p.2) =
      ∑' p : nearCopies K P R, volume L := by
    refine (measure_biUnion₀ hQc hd hm).trans ?_
    exact tsum_congr fun p => vol_rigidCopy L _ _ (hP.1 _ (hQP p.2))
  calc volume ((⋃ p ∈ P, rigidCopy K p.1 p.2) ∩ ball 0 R) * volume L
      ≤ (∑' p : nearCopies K P R, volume K) * volume L := mulR h1 _
    _ = (∑' p : nearCopies K P R, volume L) * volume K := by
        rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
          mul_comm (volume K) (volume L)]
    _ = volume (⋃ p ∈ nearCopies K P R, rigidCopy L p.1 p.2) * volume K := by rw [h2]
    _ ≤ volume ((⋃ p ∈ P, rigidCopy L p.1 p.2) ∩ ball 0 (R + 2 * D)) * volume K :=
        mulR (measure_mono hsub3) _

lemma vol_ball_eq (r : ℝ) (hr : 0 ≤ r) :
    volume (ball (0 : E3) r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : E3) 1) := by
  first
  | rw [Measure.addHaar_ball volume (0 : E3) hr, finrank_euclideanSpace_fin]
  | rw [Measure.addHaar_ball (μ := volume) (0 : E3) hr, finrank_euclideanSpace_fin]
  | simp [Measure.addHaar_ball _ _ hr]

lemma limsup_shift_le (G : ℝ → ENNReal) (c : ℝ) :
    Filter.limsup (fun R => G (R + c)) Filter.atTop ≤ Filter.limsup G Filter.atTop := by
  have h : Filter.Tendsto (fun R : ℝ => R + c) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b - c, fun a ha => by linarith⟩
  have e : Filter.limsup (fun R => G (R + c)) Filter.atTop =
      Filter.limsup G (Filter.map (fun R : ℝ => R + c) Filter.atTop) := by
    first
    | rfl
    | exact Filter.limsup_comp G (fun R : ℝ => R + c) Filter.atTop
    | simp [Filter.limsup, Filter.map_map, Function.comp_def]
  rw [e]
  exact Filter.limsup_le_limsup_of_le h

lemma limsup_mul_const' (u : ℝ → ENNReal) (x : ENNReal) (hx : x ≠ ⊤) :
    Filter.limsup (fun R => u R * x) Filter.atTop = Filter.limsup u Filter.atTop * x := by
  first
  | rw [mul_comm (Filter.limsup u Filter.atTop) x, ← ENNReal.limsup_const_mul_of_ne_top hx]
  | rw [mul_comm (Filter.limsup u Filter.atTop) x, ← ENNReal.limsup_const_mul]
  congr 1
  funext R
  exact mul_comm _ _

lemma le_of_forall_mul_ofReal {W Z : ENNReal}
    (h : ∀ q : ℝ, 1 < q → W ≤ Z * ENNReal.ofReal q) : W ≤ Z := by
  have ht : Filter.Tendsto (fun q : ℝ => Z * ENNReal.ofReal q)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (Z * ENNReal.ofReal 1)) :=
    ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
      (Or.inl (by simp))
  have hfin : W ≤ Z * ENNReal.ofReal 1 :=
    ge_of_tendsto ht (Filter.mem_of_superset self_mem_nhdsWithin fun q hq' => h q hq')
  rwa [ENNReal.ofReal_one, mul_one] at hfin

lemma limsup_transfer (a b : ℝ → ENNReal) (c : ℝ) (x y : ENNReal) (hx : x ≠ ⊤)
    (hy : y ≠ ⊤) (h : ∀ R, a R * x ≤ b (R + c) * y) :
    Filter.limsup (fun R : ℝ => a R / volume (ball (0 : E3) R)) Filter.atTop * x ≤
      Filter.limsup (fun R : ℝ => b R / volume (ball (0 : E3) R)) Filter.atTop * y := by
  apply le_of_forall_mul_ofReal
  intro q hq
  have hlim : Filter.Tendsto (fun R : ℝ => (1 + c / R) ^ 3) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun R : ℝ => c / R) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have h1 := ((tendsto_const_nhds :
      Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1)).add h0).pow 3
    have e : ((1 : ℝ) + 0) ^ 3 = 1 := by norm_num
    rw [e] at h1
    exact h1
  have hev : ∀ᶠ R in Filter.atTop, a R / volume (ball (0 : E3) R) * x ≤
      b (R + c) / volume (ball (0 : E3) (R + c)) * (y * ENNReal.ofReal q) := by
    filter_upwards [Filter.tendsto_def.1 hlim _ (Iio_mem_nhds hq),
      Filter.eventually_gt_atTop (0 : ℝ), Filter.eventually_gt_atTop (-c)] with R hR hR0 hRc
    have hR' : (1 + c / R) ^ 3 < q := hR
    have hs : 0 < R + c := by linarith
    have hVR : volume (ball (0 : E3) R) = ENNReal.ofReal (R ^ 3) * volume (ball (0 : E3) 1) :=
      vol_ball_eq R hR0.le
    have hVs : volume (ball (0 : E3) (R + c)) =
        ENNReal.ofReal ((R + c) ^ 3) * volume (ball (0 : E3) 1) := vol_ball_eq _ hs.le
    have hVR0 : volume (ball (0 : E3) R) ≠ 0 := (measure_ball_pos volume (0 : E3) hR0).ne'
    have hVRt : volume (ball (0 : E3) R) ≠ ⊤ := measure_ball_lt_top.ne
    have hVs0 : volume (ball (0 : E3) (R + c)) ≠ 0 := (measure_ball_pos volume (0 : E3) hs).ne'
    have hVst : volume (ball (0 : E3) (R + c)) ≠ ⊤ := measure_ball_lt_top.ne
    have hreal : (R + c) ^ 3 ≤ q * R ^ 3 := by
      have e : (R + c) ^ 3 = (1 + c / R) ^ 3 * R ^ 3 := by
        rw [← mul_pow, add_mul, one_mul, div_mul_cancel₀ c hR0.ne']
      rw [e]
      exact mul_le_mul_of_nonneg_right hR'.le (by positivity)
    have hle : volume (ball (0 : E3) (R + c)) ≤
        ENNReal.ofReal q * volume (ball (0 : E3) R) := by
      rw [hVs, hVR, ← mul_assoc, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ q by linarith)]
      exact mulR (ENNReal.ofReal_le_ofReal hreal) _
    have hinv : (volume (ball (0 : E3) R))⁻¹ ≤
        (volume (ball (0 : E3) (R + c)))⁻¹ * ENNReal.ofReal q := by
      rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hVs0) (Or.inl hVst)]
      calc (volume (ball (0 : E3) R))⁻¹ * volume (ball (0 : E3) (R + c))
          ≤ (volume (ball (0 : E3) R))⁻¹ * (ENNReal.ofReal q * volume (ball (0 : E3) R)) :=
            mulL hle _
        _ = ENNReal.ofReal q * ((volume (ball (0 : E3) R))⁻¹ * volume (ball (0 : E3) R)) :=
            mul_left_comm _ _ _
        _ = ENNReal.ofReal q := by rw [ENNReal.inv_mul_cancel hVR0 hVRt, mul_one]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc a R * (volume (ball (0 : E3) R))⁻¹ * x
        = (a R * x) * (volume (ball (0 : E3) R))⁻¹ := mul_right_comm _ _ _
      _ ≤ (b (R + c) * y) * ((volume (ball (0 : E3) (R + c)))⁻¹ * ENNReal.ofReal q) :=
          mul2 (h R) hinv
      _ = b (R + c) * (volume (ball (0 : E3) (R + c)))⁻¹ * (y * ENNReal.ofReal q) :=
          mul_mul_mul_comm _ _ _ _
  calc Filter.limsup (fun R : ℝ => a R / volume (ball (0 : E3) R)) Filter.atTop * x
      = Filter.limsup (fun R : ℝ => a R / volume (ball (0 : E3) R) * x) Filter.atTop :=
        (limsup_mul_const' (fun R : ℝ => a R / volume (ball (0 : E3) R)) x hx).symm
    _ ≤ Filter.limsup (fun R : ℝ => b (R + c) / volume (ball (0 : E3) (R + c)) *
          (y * ENNReal.ofReal q)) Filter.atTop := Filter.limsup_le_limsup hev
    _ = Filter.limsup (fun R : ℝ => b (R + c) / volume (ball (0 : E3) (R + c)))
          Filter.atTop * (y * ENNReal.ofReal q) :=
        limsup_mul_const' (fun R : ℝ => b (R + c) / volume (ball (0 : E3) (R + c))) _
          (ENNReal.mul_ne_top hy ENNReal.ofReal_ne_top)
    _ ≤ Filter.limsup (fun R : ℝ => b R / volume (ball (0 : E3) R)) Filter.atTop *
          (y * ENNReal.ofReal q) :=
        mulR (limsup_shift_le (fun R : ℝ => b R / volume (ball (0 : E3) R)) c) _
    _ = Filter.limsup (fun R : ℝ => b R / volume (ball (0 : E3) R)) Filter.atTop * y *
          ENNReal.ofReal q := (mul_assoc _ _ _).symm

lemma ud_transfer {K L : Set E3} (hK : IsConvexBody K) (hLK : L ⊆ K) (hL : MeasurableSet L)
    {P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)} (hP : IsPacking K P) :
    upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2) * volume L ≤
      upperDensity (⋃ p ∈ P, rigidCopy L p.1 p.2) * volume K := by
  obtain ⟨hconv, hcpt, hint⟩ := hK
  obtain ⟨D, hD⟩ := hcpt.isBounded.subset_closedBall (0 : E3)
  have hKt : volume K ≠ ⊤ := hcpt.measure_lt_top.ne
  have hLt : volume L ≠ ⊤ := ne_top_of_le_ne_top hKt (measure_mono hLK)
  unfold upperDensity
  exact limsup_transfer (fun R => volume ((⋃ p ∈ P, rigidCopy K p.1 p.2) ∩ ball 0 R))
    (fun R => volume ((⋃ p ∈ P, rigidCopy L p.1 p.2) ∩ ball 0 R)) (2 * D) _ _ hLt hKt
    (fun R => stepA hconv hint hLK hL hD hP R)

lemma density_transfer {K L : Set E3} (hK : IsConvexBody K) (hLK : L ⊆ K)
    (hL : MeasurableSet L) :
    packingDensity K * volume L ≤ packingDensity L * volume K := by
  have key : ∀ (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)), IsPacking K P →
      upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2) * volume L ≤
        packingDensity L * volume K := by
    intro P hP
    have hPL : IsPacking L P := packing_mono hLK hP
    have hle : upperDensity (⋃ p ∈ P, rigidCopy L p.1 p.2) ≤ packingDensity L :=
      le_iSup₂ (f := fun (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (_ : IsPacking L P) =>
        upperDensity (⋃ p ∈ P, rigidCopy L p.1 p.2)) P hPL
    exact (ud_transfer hK hLK hL hP).trans (mulR hle _)
  calc packingDensity K * volume L
      = ⨆ (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (_ : IsPacking K P),
          upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2) * volume L := by
        simp only [packingDensity, ENNReal.iSup_mul]
    _ ≤ packingDensity L * volume K := iSup₂_le key

theorem main : Hypothesis → Result := by
  intro hH
  unfold Result
  intro K L hK hLK hL
  calc packingDensity (closedBall (0 : E3) 1) * volume L
      ≤ packingDensity K * volume L := mulR (hH K hK) _
    _ ≤ packingDensity L * volume K := density_transfer hK hLK hL

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Hypothesis
  intro K hK
  have h := hR K K hK subset_rfl hK.2.1.isClosed.measurableSet
  have h0 : volume K ≠ 0 := by
    have hpos := isOpen_interior.measure_pos volume hK.2.2
    exact (lt_of_lt_of_le hpos (measure_mono interior_subset)).ne'
  have ht : volume K ≠ ⊤ := hK.2.1.measure_lt_top.ne
  calc packingDensity (closedBall (0 : E3) 1)
      = packingDensity (closedBall (0 : E3) 1) * (volume K * (volume K)⁻¹) := by
        rw [ENNReal.mul_inv_cancel h0 ht, mul_one]
    _ = packingDensity (closedBall (0 : E3) 1) * volume K * (volume K)⁻¹ :=
        (mul_assoc _ _ _).symm
    _ ≤ packingDensity K * volume K * (volume K)⁻¹ := mulR h _
    _ = packingDensity K := by rw [mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one]
