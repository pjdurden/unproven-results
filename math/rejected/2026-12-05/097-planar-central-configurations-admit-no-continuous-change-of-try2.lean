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
/-- Rigidity of central configurations under continuous deformation: for positive masses,
along any continuous one-parameter family of planar central configurations, all ratios of
mutual distances are constant (stated in cross-multiplied form). -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ → (∀ t, IsCentralConfiguration m (γ t)) →
      ∀ (i j k l : Fin n) (t s : ℝ),
        ‖γ t i - γ t j‖ * ‖γ s k - γ s l‖ = ‖γ s i - γ s j‖ * ‖γ t k - γ t l‖

-- @@ Proof
theorem ratio_eq_of_similar {n : ℕ} (y x : Fin n → Plane) (h : SimilarConfig y x)
    (i j k l : Fin n) :
    ‖x i - x j‖ / ‖x k - x l‖ = ‖y i - y j‖ / ‖y k - y l‖ := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  have key : ∀ p q, ‖x p - x q‖ = |a| * ‖y p - y q‖ := by
    intro p q
    rw [hx p, hx q]
    have e : a • R (y p) + b - (a • R (y q) + b) = a • R (y p - y q) := by
      rw [map_sub, smul_sub]; abel
    rw [e, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  rw [key, key, mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

theorem main : Hypothesis → Result := by
  intro hH n m hm γ hγ hcc i j k l t s
  obtain ⟨S, hSfin, hS⟩ := hH n m hm
  by_cases hkl : k = l
  · subst hkl; simp
  have hden : ∀ u, ‖γ u k - γ u l‖ ≠ 0 := by
    intro u
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact fun h => hkl ((hcc u).1 h)
  set g : ℝ → ℝ := fun u => ‖γ u i - γ u j‖ / ‖γ u k - γ u l‖ with hg
  have hc : ∀ p, Continuous fun u => γ u p := fun p => (continuous_apply p).comp hγ
  have hcont : Continuous g :=
    (((hc i).sub (hc j)).norm).div (((hc k).sub (hc l)).norm) hden
  have hrange : Set.range g ⊆
      (fun y : Fin n → Plane => ‖y i - y j‖ / ‖y k - y l‖) '' S := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨y, hyS, hy⟩ := hS (γ u) (hcc u)
    exact ⟨y, hyS, (ratio_eq_of_similar y (γ u) hy i j k l).symm⟩
  have hfin : (Set.range g).Finite := (hSfin.image _).subset hrange
  have hconst : g t = g s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (Set.Icc_infinite hlt) (hfin.subset (intermediate_value_univ t s hcont))
    · exact (Set.Icc_infinite hlt) (hfin.subset (intermediate_value_univ s t hcont))
  have h2 : ‖γ t i - γ t j‖ / ‖γ t k - γ t l‖ = ‖γ s i - γ s j‖ / ‖γ s k - γ s l‖ := hconst
  rw [div_eq_iff (hden t), div_mul_eq_mul_div, eq_div_iff (hden s)] at h2
  linarith
