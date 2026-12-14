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
/-- The ratio of the distance between bodies `i` and `j` to the distance between
bodies `k` and `l`. -/
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- For any positive masses and any choice of four bodies, the ratio of two mutual
distances takes only finitely many values over all planar central configurations. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ i j k l : Fin n,
      {r : ℝ | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧ r = distRatio x i j k l}.Finite

-- @@ Proof
lemma norm_sub_similar {n : ℕ} {x y : Fin n → Plane} {a : ℝ}
    {R : Plane ≃ₗᵢ[ℝ] Plane} {b : Plane}
    (h : ∀ i, x i = a • R (y i) + b) (i j : Fin n) :
    ‖x i - x j‖ = |a| * ‖y i - y j‖ := by
  have hx : x i - x j = a • R (y i - y j) := by
    rw [h i, h j, map_sub, smul_sub]
    abel
  rw [hx, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

lemma distRatio_similar {n : ℕ} {x y : Fin n → Plane} {a : ℝ}
    {R : Plane ≃ₗᵢ[ℝ] Plane} {b : Plane} (ha : a ≠ 0)
    (h : ∀ i, x i = a • R (y i) + b) (i j k l : Fin n) :
    distRatio x i j k l = distRatio y i j k l := by
  unfold distRatio
  rw [norm_sub_similar h i j, norm_sub_similar h k l,
    mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

theorem main : Hypothesis → Result := by
  intro hH n m hm i j k l
  obtain ⟨S, hS, hcov⟩ := hH n m hm
  apply (hS.image (fun y : Fin n → Plane => distRatio y i j k l)).subset
  rintro r ⟨x, hx, rfl⟩
  obtain ⟨y, hyS, a, R, b, ha, hxy⟩ := hcov x hx
  exact ⟨y, hyS, (distRatio_similar ha hxy i j k l).symm⟩
