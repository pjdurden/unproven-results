-- @@ Hyp
/-- The Euclidean plane, where Smale's sixth problem is posed. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Center of mass of the point masses `m i` placed at `x i`. -/
def centerOfMass {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : Plane :=
  (∑ i, m i)⁻¹ • ∑ i, m i • x i

/-- `x` is a central configuration for the masses `m`: the bodies are at distinct
points, and there is one real constant `lam` such that, for every body, the Newtonian
acceleration (gravitational constant 1) equals `lam` times its position relative to
the center of mass. -/
def IsCentralConfiguration {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : Prop :=
  Function.Injective x ∧
    ∃ lam : ℝ, ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)

/-- Two configurations are similar if one is obtained from the other by a
nonzero scaling, an isometry of the plane, and a translation. -/
def SimilarConfig {n : ℕ} (x y : Fin n → Plane) : Prop :=
  ∃ (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane),
    a ≠ 0 ∧ ∀ i, y i = a • R (x i) + b

/-- Smale's sixth problem (finiteness of relative equilibria / central configurations):
for every `n` and every choice of positive masses, the planar central configurations
fall into only finitely many similarity classes. -/
def Hypothesis : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ S : Set (Fin n → Plane), S.Finite ∧
      ∀ x : Fin n → Plane, IsCentralConfiguration m x →
        ∃ y ∈ S, SimilarConfig y x

-- @@ Stmt
/-- For each `n` and positive masses, the set of all angles `∠ (x i) (x j) (x k)`
occurring among the bodies of planar central configurations is finite. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {θ : ℝ | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧
      ∃ i j k : Fin n, θ = EuclideanGeometry.angle (x i) (x j) (x k)}.Finite

-- @@ Proof
theorem isometry_angle_eq (R : Plane ≃ₗᵢ[ℝ] Plane) (u v : Plane) :
    InnerProductGeometry.angle u v = InnerProductGeometry.angle (R u) (R v) := by
  first
  | exact (R.toLinearIsometry.angle_map u v).symm
  | (unfold InnerProductGeometry.angle
     rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
       LinearIsometryEquiv.norm_map])

theorem similar_angle_eq {n : ℕ} (y x : Fin n → Plane) (h : SimilarConfig y x)
    (i j k : Fin n) :
    EuclideanGeometry.angle (y i) (y j) (y k) = EuclideanGeometry.angle (x i) (x j) (x k) := by
  obtain ⟨a, R, b, ha, hxy⟩ := h
  have key : ∀ u v : Plane, a • R u + b - (a • R v + b) = a • R (u - v) := by
    intro u v
    rw [map_sub, smul_sub]
    abel
  simp only [hxy]
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  rw [key, key, InnerProductGeometry.angle_smul_smul ha]
  exact isometry_angle_eq R _ _

theorem main : Hypothesis → Result := by
  intro h n m hm
  obtain ⟨S, hS, hcov⟩ := h n m hm
  have hfin : (⋃ y ∈ S, Set.range (fun t : Fin n × Fin n × Fin n =>
      EuclideanGeometry.angle (y t.1) (y t.2.1) (y t.2.2))).Finite :=
    hS.biUnion (fun y _ => Set.finite_range _)
  refine hfin.subset ?_
  rintro θ ⟨x, hx, i, j, k, rfl⟩
  obtain ⟨y, hyS, hsim⟩ := hcov x hx
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨y, hyS, (i, j, k), ?_⟩
  show EuclideanGeometry.angle (y i) (y j) (y k) = EuclideanGeometry.angle (x i) (x j) (x k)
  exact similar_angle_eq y x hsim i j k
