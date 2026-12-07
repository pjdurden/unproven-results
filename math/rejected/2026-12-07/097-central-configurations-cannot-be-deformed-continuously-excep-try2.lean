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
/-- Rigidity of central configurations: along any continuous path of central
configurations with fixed positive masses, all ratios of mutual distances are constant,
i.e. `r_ij(t) * r_kl(s) = r_ij(s) * r_kl(t)`. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ (s t : ℝ) (i j k l : Fin n),
          ‖γ t i - γ t j‖ * ‖γ s k - γ s l‖ = ‖γ s i - γ s j‖ * ‖γ t k - γ t l‖

-- @@ Proof
/-- Normalized mutual-distance table. -/
def distShape {n : ℕ} (x : Fin n → Plane) : Fin n → Fin n → ℝ :=
  fun i j => ‖x i - x j‖ / ∑ k, ∑ l, ‖x k - x l‖

lemma dist_similar {n : ℕ} (y x : Fin n → Plane) (h : SimilarConfig y x) :
    distShape x = distShape y := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  have hd : ∀ i j, ‖x i - x j‖ = |a| * ‖y i - y j‖ := by
    intro i j
    rw [hx i, hx j]
    rw [show a • R (y i) + b - (a • R (y j) + b) = a • (R (y i - y j)) by
      rw [map_sub, smul_sub]; abel]
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  funext i j
  unfold distShape
  simp_rw [hd]
  simp_rw [← Finset.mul_sum]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr ha)

lemma const_of_finite_range (g : ℝ → ℝ) (hg : Continuous g) (F : Set ℝ)
    (hF : F.Finite) (hr : ∀ u, g u ∈ F) (s t : ℝ) : g s = g t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.Icc_infinite h (hF.subset (fun y hy => by
      obtain ⟨c, rfl⟩ := intermediate_value_univ s t hg hy
      exact hr c))
  · exact Set.Icc_infinite h (hF.subset (fun y hy => by
      obtain ⟨c, rfl⟩ := intermediate_value_univ t s hg hy
      exact hr c))

theorem main : Hypothesis → Result := by
  intro H n m hm γ hγ hcc s t i j k l
  by_cases hsub : ∃ a b : Fin n, a ≠ b
  swap
  · simp only [not_exists, ne_eq, not_not] at hsub
    rw [hsub i j, hsub k l]
    simp
  obtain ⟨a, b, hab⟩ := hsub
  obtain ⟨S, hS, hcover⟩ := H n m hm
  have hpos : ∀ u, 0 < ∑ k, ∑ l, ‖γ u k - γ u l‖ := by
    intro u
    have hne : γ u a ≠ γ u b := fun h => hab ((hcc u).1 h)
    have h1 : 0 < ‖γ u a - γ u b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h2 : ‖γ u a - γ u b‖ ≤ ∑ l, ‖γ u a - γ u l‖ :=
      Finset.single_le_sum (f := fun l => ‖γ u a - γ u l‖)
        (fun l _ => norm_nonneg _) (Finset.mem_univ b)
    have h3 : ∑ l, ‖γ u a - γ u l‖ ≤ ∑ k, ∑ l, ‖γ u k - γ u l‖ :=
      Finset.single_le_sum (f := fun k => ∑ l, ‖γ u k - γ u l‖)
        (fun k _ => Finset.sum_nonneg (fun l _ => norm_nonneg _)) (Finset.mem_univ a)
    linarith
  have hc : ∀ p q : Fin n, Continuous fun u => ‖γ u p - γ u q‖ := fun p q =>
    (((continuous_apply p).comp hγ).sub ((continuous_apply q).comp hγ)).norm
  have hD : Continuous fun u => ∑ k, ∑ l, ‖γ u k - γ u l‖ := by
    fun_prop
  have key : ∀ p q : Fin n,
      ‖γ t p - γ t q‖ / (∑ k, ∑ l, ‖γ t k - γ t l‖)
        = ‖γ s p - γ s q‖ / (∑ k, ∑ l, ‖γ s k - γ s l‖) := by
    intro p q
    have hcont : Continuous fun u => ‖γ u p - γ u q‖ / ∑ k, ∑ l, ‖γ u k - γ u l‖ :=
      (hc p q).div hD (fun u => (hpos u).ne')
    have hr : ∀ u, (fun u => ‖γ u p - γ u q‖ / ∑ k, ∑ l, ‖γ u k - γ u l‖) u
        ∈ (fun D : Fin n → Fin n → ℝ => D p q) '' (distShape '' S) := by
      intro u
      obtain ⟨y, hy, hsim⟩ := hcover (γ u) (hcc u)
      refine ⟨distShape y, ⟨y, hy, rfl⟩, ?_⟩
      show distShape y p q = ‖γ u p - γ u q‖ / ∑ k, ∑ l, ‖γ u k - γ u l‖
      rw [← dist_similar y (γ u) hsim]
      rfl
    exact const_of_finite_range _ hcont _ ((hS.image _).image _) hr t s
  have h1 := key i j
  have h2 := key k l
  rw [div_eq_div_iff (hpos t).ne' (hpos s).ne'] at h1 h2
  apply mul_right_cancel₀ (hpos s).ne'
  linear_combination ‖γ s k - γ s l‖ * h1 - ‖γ s i - γ s j‖ * h2
