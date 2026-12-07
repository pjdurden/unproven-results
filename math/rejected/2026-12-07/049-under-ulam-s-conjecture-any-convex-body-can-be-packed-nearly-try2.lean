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
/-- Every convex body can be packed with upper density exceeding any threshold
that is beaten by some packing of unit balls. -/
def Result : Prop :=
  ∀ K : Set E3, IsConvexBody K →
    ∀ P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3),
      IsPacking (Metric.closedBall (0 : E3) 1) P →
      ∀ t : ENNReal,
        t < upperDensity (⋃ p ∈ P, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2) →
        ∃ Q : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking K Q ∧
          t < upperDensity (⋃ p ∈ Q, rigidCopy K p.1 p.2)

-- @@ Proof
theorem packing_le_density (K : Set E3) (P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3))
    (hP : IsPacking K P) :
    upperDensity (⋃ p ∈ P, rigidCopy K p.1 p.2) ≤ packingDensity K := by
  unfold packingDensity
  exact le_iSup₂ (f := fun (Q : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3)) (_ : IsPacking K Q) =>
    upperDensity (⋃ p ∈ Q, rigidCopy K p.1 p.2)) P hP

theorem exists_packing_of_lt (K : Set E3) (t : ENNReal) (h : t < packingDensity K) :
    ∃ Q : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3), IsPacking K Q ∧
      t < upperDensity (⋃ p ∈ Q, rigidCopy K p.1 p.2) := by
  unfold packingDensity at h
  obtain ⟨Q, hQ⟩ := lt_iSup_iff.1 h
  obtain ⟨hQp, hQ'⟩ := lt_iSup_iff.1 hQ
  exact ⟨Q, hQp, hQ'⟩

theorem main : Hypothesis → Result := by
  intro h K hK P hP t ht
  have h1 := packing_le_density (Metric.closedBall (0 : E3) 1) P hP
  have h2 : t < packingDensity K := lt_of_lt_of_le (lt_of_lt_of_le ht h1) (h K hK)
  exact exists_packing_of_lt K t h2

theorem reverse : Result → Hypothesis := by
  intro hR K hK
  have key : ∀ P : Set ((E3 ≃ₗᵢ[ℝ] E3) × E3),
      IsPacking (Metric.closedBall (0 : E3) 1) P →
      upperDensity (⋃ p ∈ P, rigidCopy (Metric.closedBall (0 : E3) 1) p.1 p.2)
        ≤ packingDensity K := by
    intro P hP
    apply le_of_forall_lt
    intro t ht
    obtain ⟨Q, hQ, hQ'⟩ := hR K hK P hP t ht
    exact lt_of_lt_of_le hQ' (packing_le_density K Q hQ)
  unfold packingDensity at key ⊢
  exact iSup₂_le key
