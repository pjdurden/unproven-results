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
/-- Removing any Lebesgue-null set from a convex body in three-space leaves a set
whose maximal packing density is at least that of the open unit ball. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K → ∀ N : Set E3, MeasureTheory.volume N = 0 →
    packingDensity (Metric.ball (0 : E3) 1) ≤ packingDensity (K \ N)

-- @@ Proof
open MeasureTheory

/-- The rigid motion `x ↦ A x + v` as a homeomorphism. -/
def rig (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : E3 ≃ₜ E3 :=
  A.toHomeomorph.trans (Homeomorph.addRight v)

lemma rig_apply (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : ⇑(rig A v) = fun x => A x + v := by
  funext x
  rfl

lemma copy_eq (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    rigidCopy K A v = rig A v '' K := by
  unfold rigidCopy
  rw [rig_apply]

lemma interior_copy (K : Set E3) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    interior (rigidCopy K A v) = rig A v '' interior K := by
  rw [copy_eq]
  exact ((rig A v).image_interior K).symm

lemma mem_copy {K : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {v y : E3} (hy : y ∈ K) :
    A y + v ∈ rigidCopy K A v := by
  unfold rigidCopy
  exact ⟨y, hy, rfl⟩

lemma volume_copy_null (N : Set E3) (hN : volume N = 0) (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) :
    volume (rigidCopy N A v) = 0 := by
  have hd : Differentiable ℝ (fun x : E3 => A x + v) := by
    fun_prop
  unfold rigidCopy
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (μ := volume) hd.differentiableOn hN

lemma upperDensity_le_of (U V : Set E3)
    (h : ∀ R : ℝ, volume (U ∩ Metric.ball (0 : E3) R) ≤ volume (V ∩ Metric.ball (0 : E3) R)) :
    upperDensity U ≤ upperDensity V := by
  unfold upperDensity
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun R => ?_)
  have hR := h R
  exact ENNReal.div_le_div_right hR _

lemma pd_le (S T : Set E3)
    (hint : ∀ (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3),
      interior (rigidCopy T A v) ⊆ interior (rigidCopy S A v))
    (hdens : ∀ P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking S P →
      upperDensity (⋃ p ∈ P, rigidCopy S p.1 p.2) ≤
        upperDensity (⋃ p ∈ P, rigidCopy T p.1 p.2)) :
    packingDensity S ≤ packingDensity T := by
  unfold packingDensity
  refine iSup₂_le fun P hP => ?_
  have hPT : IsPacking T P :=
    ⟨hP.1, fun p hp q hq hpq => (hP.2 hp hq hpq).mono (hint _ _) (hint _ _)⟩
  exact (hdens P hP).trans (le_iSup₂_of_le P hPT le_rfl)

lemma open_le_closed :
    packingDensity (Metric.ball (0 : E3) 1) ≤ packingDensity (Metric.closedBall (0 : E3) 1) := by
  have : Nontrivial E3 := by
    first
    | infer_instance
    | exact Module.nontrivial_of_finrank_eq_succ (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    | exact Module.nontrivial_of_finrank_pos (by simp)
  refine pd_le _ _ (fun A v => ?_) (fun P _ => ?_)
  · rw [interior_copy, interior_copy, interior_closedBall (0 : E3) one_ne_zero,
      Metric.isOpen_ball.interior_eq]
  · apply upperDensity_le_of
    intro R
    apply measure_mono
    apply Set.inter_subset_inter_left
    apply Set.iUnion₂_mono
    intro p _
    unfold rigidCopy
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, Metric.ball_subset_closedBall hy, rfl⟩

lemma pd_diff_null (K : Set E3) (hK : IsConvexBody K) (N : Set E3) (hN : volume N = 0) :
    packingDensity K ≤ packingDensity (K \ N) := by
  refine pd_le K (K \ N) (fun A v => interior_mono ?_) ?_
  · unfold rigidCopy
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, rfl⟩
  intro P hP
  have hpd : P.PairwiseDisjoint
      (fun p : (E3 ≃ₗᵢ[ℝ] E3) × E3 => interior (rigidCopy K p.1 p.2)) := hP.2
  have hcount : P.Countable := by
    refine hpd.countable_of_isOpen (fun p _ => isOpen_interior) (fun p _ => ?_)
    rw [interior_copy]
    exact hK.2.2.image _
  have hM : volume (⋃ p ∈ P, rigidCopy N p.1 p.2) = 0 :=
    (measure_biUnion_null_iff hcount).2 fun p _ => volume_copy_null N hN p.1 p.2
  apply upperDensity_le_of
  intro R
  have hsub : (⋃ p ∈ P, rigidCopy K p.1 p.2) ∩ Metric.ball (0 : E3) R ⊆
      ((⋃ p ∈ P, rigidCopy (K \ N) p.1 p.2) ∩ Metric.ball (0 : E3) R) ∪
        ⋃ p ∈ P, rigidCopy N p.1 p.2 := by
    rintro x ⟨hxU, hxB⟩
    rw [Set.mem_iUnion₂] at hxU
    obtain ⟨p, hp, hx⟩ := hxU
    unfold rigidCopy at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_cases hyN : y ∈ N
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, mem_copy hyN⟩)
    · exact Or.inl ⟨Set.mem_iUnion₂.2 ⟨p, hp, mem_copy ⟨hy, hyN⟩⟩, hxB⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hM, add_zero]))

theorem main : Hypothesis → Result := by
  intro h K hK N hN
  exact (open_le_closed.trans (h K hK)).trans (pd_diff_null K hK N hN)
