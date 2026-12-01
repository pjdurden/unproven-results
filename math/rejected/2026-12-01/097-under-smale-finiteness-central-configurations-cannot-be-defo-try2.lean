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
/-- Shape rigidity of central configurations: along any continuous path of planar central
configurations for fixed positive masses, every ratio of two mutual distances is constant. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
      ∀ i j k l : Fin n, k ≠ l → ∀ s t : ℝ,
        ‖γ s i - γ s j‖ / ‖γ s k - γ s l‖ = ‖γ t i - γ t j‖ / ‖γ t k - γ t l‖

-- @@ Proof
lemma ratio_similar {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig y x)
    (i j k l : Fin n) :
    ‖x i - x j‖ / ‖x k - x l‖ = ‖y i - y j‖ / ‖y k - y l‖ := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  have key : ∀ p q, ‖x p - x q‖ = |a| * ‖y p - y q‖ := by
    intro p q
    rw [hx p, hx q]
    have e : a • R (y p) + b - (a • R (y q) + b) = a • R (y p - y q) := by
      rw [map_sub, smul_sub]; abel
    rw [e, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  rw [key, key]
  have h0 : |a| ≠ 0 := abs_ne_zero.mpr ha
  rw [mul_div_mul_left _ _ h0]

theorem main : Hypothesis → Result := by
  intro hH n m hm γ hγ hcc i j k l hkl s t
  obtain ⟨S, hS, hcov⟩ := hH n m hm
  have hcont : Continuous (fun t => ‖γ t i - γ t j‖ / ‖γ t k - γ t l‖) := by
    refine Continuous.div ?_ ?_ ?_
    · exact ((continuous_pi_iff.mp hγ i).sub (continuous_pi_iff.mp hγ j)).norm
    · exact ((continuous_pi_iff.mp hγ k).sub (continuous_pi_iff.mp hγ l)).norm
    · intro u
      show ‖γ u k - γ u l‖ ≠ 0
      rw [norm_ne_zero_iff, sub_ne_zero]
      exact fun h => hkl ((hcc u).1 h)
  have hfin : (Set.range (fun t => ‖γ t i - γ t j‖ / ‖γ t k - γ t l‖)).Finite := by
    apply (hS.image (fun y : Fin n → Plane => ‖y i - y j‖ / ‖y k - y l‖)).subset
    rintro _ ⟨u, rfl⟩
    obtain ⟨y, hyS, hsim⟩ := hcov (γ u) (hcc u)
    exact ⟨y, hyS, (ratio_similar hsim i j k l).symm⟩
  have hpc := isPreconnected_range hcont
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Set.Icc_infinite h)
      (hfin.subset (hpc.Icc_subset (Set.mem_range_self s) (Set.mem_range_self t)))
  · exact (Set.Icc_infinite h)
      (hfin.subset (hpc.Icc_subset (Set.mem_range_self t) (Set.mem_range_self s)))
