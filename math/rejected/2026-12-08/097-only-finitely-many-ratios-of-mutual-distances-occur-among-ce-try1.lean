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
/-- Ratio of the distance between bodies `i, j` to the distance between bodies `k, l`. -/
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- For every choice of positive masses, only finitely many real numbers occur as a ratio
of two mutual distances in some planar central configuration. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {r : ℝ | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧
        ∃ i j k l : Fin n, r = distRatio x i j k l}.Finite

-- @@ Proof
lemma dist_similar {n : ℕ} (y : Fin n → Plane) (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (b : Plane) (p q : Fin n) :
    ‖(a • R (y p) + b) - (a • R (y q) + b)‖ = |a| * ‖y p - y q‖ := by
  have h : (a • R (y p) + b) - (a • R (y q) + b) = a • R (y p - y q) := by
    rw [map_sub, smul_sub]
    abel
  rw [h, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

lemma distRatio_similar {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig y x)
    (i j k l : Fin n) : distRatio x i j k l = distRatio y i j k l := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  simp only [distRatio, hx]
  rw [dist_similar y a R b i j, dist_similar y a R b k l,
    mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

theorem main : Hypothesis → Result := by
  intro hH n m hm
  obtain ⟨S, hS, hcov⟩ := hH n m hm
  have hfin : (⋃ y ∈ S, Set.range
      (fun p : Fin n × Fin n × Fin n × Fin n =>
        distRatio y p.1 p.2.1 p.2.2.1 p.2.2.2)).Finite :=
    hS.biUnion (fun y _ => Set.finite_range _)
  refine hfin.subset ?_
  rintro r ⟨x, hx, i, j, k, l, rfl⟩
  obtain ⟨y, hyS, hsim⟩ := hcov x hx
  simp only [Set.mem_iUnion, Set.mem_range]
  exact ⟨y, hyS, (i, j, k, l), (distRatio_similar hsim i j k l).symm⟩
