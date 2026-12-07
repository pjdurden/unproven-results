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
/-- Normalized mutual-distance table of a configuration: each mutual distance divided
by the sum of all mutual distances. -/
def distShape {n : ℕ} (x : Fin n → Plane) : Fin n → Fin n → ℝ :=
  fun i j => ‖x i - x j‖ / ∑ k, ∑ l, ‖x k - x l‖

/-- For positive masses, central configurations realize only finitely many
normalized distance tables. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {D : Fin n → Fin n → ℝ | ∃ x : Fin n → Plane,
        IsCentralConfiguration m x ∧ distShape x = D}.Finite

-- @@ Proof
lemma norm_sub_of_similar {n : ℕ} {x y : Fin n → Plane} (a : ℝ)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) (h : ∀ i, x i = a • R (y i) + b)
    (i j : Fin n) : ‖x i - x j‖ = |a| * ‖y i - y j‖ := by
  rw [h i, h j, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

lemma distShape_similar {n : ℕ} {x y : Fin n → Plane} (hs : SimilarConfig y x) :
    distShape x = distShape y := by
  obtain ⟨a, R, b, ha, h⟩ := hs
  funext i j
  simp only [distShape, norm_sub_of_similar a R b h]
  simp_rw [← Finset.mul_sum]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr ha)

theorem main : Hypothesis → Result := by
  intro H n m hm
  obtain ⟨S, hS, hcov⟩ := H n m hm
  apply (hS.image distShape).subset
  rintro D ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hsim⟩ := hcov x hx
  exact ⟨y, hy, (distShape_similar hsim).symm⟩
