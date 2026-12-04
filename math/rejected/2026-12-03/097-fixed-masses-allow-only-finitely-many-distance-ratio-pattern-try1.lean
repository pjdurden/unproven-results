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
/-- The table of all ratios of mutual distances of a configuration. -/
def distRatios {n : ℕ} (x : Fin n → Plane) : Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun i j k l => ‖x i - x j‖ / ‖x k - x l‖

/-- For any positive masses, the central configurations realize only finitely many
tables of mutual distance ratios. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {r | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧ r = distRatios x}.Finite

-- @@ Proof
lemma dist_similar {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig y x) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i j, ‖x i - x j‖ = c * ‖y i - y j‖ := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  refine ⟨|a|, abs_ne_zero.mpr ha, fun i j => ?_⟩
  rw [hx i, hx j]
  have hdiff : a • R (y i) + b - (a • R (y j) + b) = a • R (y i - y j) := by
    rw [map_sub, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]

lemma distRatios_similar {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig y x) :
    distRatios x = distRatios y := by
  obtain ⟨c, hc, hd⟩ := dist_similar h
  funext i j k l
  simp only [distRatios, hd]
  exact mul_div_mul_left _ _ hc

theorem main : Hypothesis → Result := by
  intro H n m hm
  obtain ⟨S, hS, hcov⟩ := H n m hm
  refine (hS.image distRatios).subset ?_
  rintro r ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hsim⟩ := hcov x hx
  exact ⟨y, hy, (distRatios_similar hsim).symm⟩
