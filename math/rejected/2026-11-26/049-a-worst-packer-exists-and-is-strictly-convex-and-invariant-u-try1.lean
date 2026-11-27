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
/-- `K` is a worst packer: a convex body whose maximal packing density is no
larger than that of any other convex body. -/
def IsWorstPacker (K : Set E3) : Prop :=
  IsConvexBody K ∧ ∀ L : Set E3, IsConvexBody L → packingDensity K ≤ packingDensity L

/-- There is a worst packer among convex bodies in ℝ³ that is strictly convex
and is mapped onto itself by every linear isometry of ℝ³. -/
def Result : Prop :=
  ∃ K : Set E3, IsWorstPacker K ∧ StrictConvex ℝ K ∧
    ∀ A : E3 ≃ₗᵢ[ℝ] E3, A '' K = K

-- @@ Proof
lemma unitBall_isConvexBody : IsConvexBody (Metric.closedBall (0 : E3) 1) := by
  refine ⟨convex_closedBall 0 1, isCompact_closedBall 0 1, ?_⟩
  first
    | exact ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)⟩
    | (rw [interior_closedBall (0 : E3) one_ne_zero]
       exact ⟨0, Metric.mem_ball_self one_pos⟩)

lemma unitBall_strictConvex : StrictConvex ℝ (Metric.closedBall (0 : E3) 1) := by
  first
    | exact strictConvex_closedBall ℝ (0 : E3) 1
    | exact strictConvex_closedBall (0 : E3) 1

lemma unitBall_isometry_invariant (A : E3 ≃ₗᵢ[ℝ] E3) :
    A '' Metric.closedBall (0 : E3) 1 = Metric.closedBall (0 : E3) 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
  · intro hx
    refine ⟨A.symm x, ?_, by simp⟩
    simpa [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx

theorem main : Hypothesis → Result := by
  intro h
  refine ⟨Metric.closedBall (0 : E3) 1, ⟨unitBall_isConvexBody, ?_⟩,
    unitBall_strictConvex, unitBall_isometry_invariant⟩
  intro L hL
  exact h L hL
