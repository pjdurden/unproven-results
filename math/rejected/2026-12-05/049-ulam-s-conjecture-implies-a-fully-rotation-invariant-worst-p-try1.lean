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
/-- There is a convex body, invariant under every linear isometry of ℝ³,
whose maximal packing density is the smallest among all convex bodies. -/
def Result : Prop :=
  ∃ K₀ : Set E3, IsConvexBody K₀ ∧
    (∀ A : E3 ≃ₗᵢ[ℝ] E3, A '' K₀ = K₀) ∧
    ∀ K : Set E3, IsConvexBody K → packingDensity K₀ ≤ packingDensity K

-- @@ Proof
theorem ball_isConvexBody : IsConvexBody (Metric.closedBall (0 : E3) 1) := by
  refine ⟨convex_closedBall _ _, isCompact_closedBall _ _, ?_⟩
  exact ⟨0, mem_interior.2 ⟨Metric.ball (0 : E3) 1, Metric.ball_subset_closedBall,
    Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩⟩

theorem ball_invariant (A : E3 ≃ₗᵢ[ℝ] E3) :
    A '' Metric.closedBall (0 : E3) 1 = Metric.closedBall (0 : E3) 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  · intro hx
    refine ⟨A.symm x, ?_, by simp⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hx

theorem main : Hypothesis → Result := by
  intro h
  exact ⟨Metric.closedBall (0 : E3) 1, ball_isConvexBody, ball_invariant, h⟩
