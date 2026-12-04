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
/-- For any positive masses, every continuous one-parameter family of planar central
configurations moves only by a uniform rescaling of all mutual distances: any two
members of the family have all their mutual distances in one common positive ratio. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ x : ℝ → (Fin n → Plane), Continuous x →
      (∀ t, IsCentralConfiguration m (x t)) →
        ∀ s t : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ i j : Fin n, ‖x t i - x t j‖ = c * ‖x s i - x s j‖

-- @@ Proof
lemma norm_sub_of_similar {n : ℕ} {y x : Fin n → Plane} (h : SimilarConfig y x) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ i j, ‖x i - x j‖ = |a| * ‖y i - y j‖ := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  refine ⟨a, ha, fun i j => ?_⟩
  rw [hx i, hx j]
  have hsub : a • R (y i) + b - (a • R (y j) + b) = a • R (y i - y j) := by
    rw [map_sub, smul_sub]; abel
  rw [hsub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

lemma ratio_eq_of_similar {n : ℕ} {y x : Fin n → Plane} (h : SimilarConfig y x)
    (i j k l : Fin n) :
    ‖x i - x j‖ / ‖x k - x l‖ = ‖y i - y j‖ / ‖y k - y l‖ := by
  obtain ⟨a, ha, hd⟩ := norm_sub_of_similar h
  rw [hd i j, hd k l]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr ha)

lemma const_of_finite_range {f : ℝ → ℝ} (hf : Continuous f) {T : Set ℝ} (hT : T.Finite)
    (hm : ∀ u, f u ∈ T) (s t : ℝ) : f s = f t := by
  by_contra hne
  have hsub : Set.uIcc (f s) (f t) ⊆ T := by
    intro z hz
    obtain ⟨u, -, rfl⟩ := intermediate_value_uIcc hf.continuousOn hz
    exact hm u
  have hinf : (Set.uIcc (f s) (f t)).Infinite := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Set.Icc_infinite h).mono Set.Icc_subset_uIcc
    · exact (Set.Icc_infinite h).mono Set.Icc_subset_uIcc'
  exact hinf (hT.subset hsub)

lemma ratio_const (hyp : Hypothesis) {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {x : ℝ → (Fin n → Plane)} (hx : Continuous x)
    (hcc : ∀ t, IsCentralConfiguration m (x t)) {k l : Fin n} (hkl : k ≠ l)
    (i j : Fin n) (s t : ℝ) :
    ‖x s i - x s j‖ / ‖x s k - x s l‖ = ‖x t i - x t j‖ / ‖x t k - x t l‖ := by
  obtain ⟨S, hS, hcov⟩ := hyp n m hm
  have hTf : ((fun y : Fin n → Plane => ‖y i - y j‖ / ‖y k - y l‖) '' S).Finite :=
    hS.image _
  have hne : ∀ u, ‖x u k - x u l‖ ≠ 0 := fun u =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hkl ((hcc u).1 h)))
  have hA : Continuous (fun u => ‖x u i - x u j‖) :=
    (((continuous_apply i).comp hx).sub ((continuous_apply j).comp hx)).norm
  have hB : Continuous (fun u => ‖x u k - x u l‖) :=
    (((continuous_apply k).comp hx).sub ((continuous_apply l).comp hx)).norm
  have hcont : Continuous (fun u => ‖x u i - x u j‖ / ‖x u k - x u l‖) := by
    simp only [div_eq_mul_inv]
    exact hA.mul (hB.inv₀ hne)
  have hmaps : ∀ u, (fun u => ‖x u i - x u j‖ / ‖x u k - x u l‖) u ∈
      ((fun y : Fin n → Plane => ‖y i - y j‖ / ‖y k - y l‖) '' S) := by
    intro u
    obtain ⟨y, hyS, hsim⟩ := hcov (x u) (hcc u)
    exact ⟨y, hyS, (ratio_eq_of_similar hsim i j k l).symm⟩
  exact const_of_finite_range hcont hTf hmaps s t

theorem main : Hypothesis → Result := by
  intro hyp n m hm x hx hcc s t
  by_cases h : ∃ k l : Fin n, k ≠ l
  · obtain ⟨k, l, hkl⟩ := h
    have hpos : ∀ u, 0 < ‖x u k - x u l‖ := fun u =>
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hkl ((hcc u).1 h)))
    refine ⟨‖x t k - x t l‖ / ‖x s k - x s l‖, div_pos (hpos t) (hpos s), fun i j => ?_⟩
    have hr := ratio_const hyp hm hx hcc hkl i j s t
    rw [div_eq_div_iff (hpos s).ne' (hpos t).ne'] at hr
    rw [div_mul_eq_mul_div, eq_div_iff (hpos s).ne']
    linear_combination hr.symm
  · push Not at h
    refine ⟨1, one_pos, fun i j => ?_⟩
    rw [h i j]
    simp
