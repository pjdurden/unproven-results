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
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- For positive masses, central configurations realize only finitely many
tables of mutual distance ratios. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {f : Fin n → Fin n → Fin n → Fin n → ℝ |
      ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧ f = distRatio x}.Finite

-- @@ Proof
lemma dist_eq (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b u v : Plane) :
    ‖a • R u + b - (a • R v + b)‖ = |a| * ‖u - v‖ := by
  rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub R u v, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

lemma similar_ratio {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig y x) :
    distRatio x = distRatio y := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  funext i j k l
  simp only [distRatio, hx, dist_eq]
  have h0 : |a| ≠ 0 := abs_ne_zero.mpr ha
  rw [mul_div_mul_left _ _ h0]

theorem main : Hypothesis → Result := by
  intro hH n m hm
  obtain ⟨S, hS, hcov⟩ := hH n m hm
  apply (hS.image distRatio).subset
  rintro f ⟨x, hx, rfl⟩
  obtain ⟨y, hyS, hyx⟩ := hcov x hx
  exact ⟨y, hyS, (similar_ratio hyx).symm⟩
