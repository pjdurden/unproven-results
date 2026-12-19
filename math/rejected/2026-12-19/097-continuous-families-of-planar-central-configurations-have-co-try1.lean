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
/-- Rigidity of central configurations: along any continuous one-parameter family of
planar central configurations for fixed positive masses, every ratio of mutual distances
is constant, so the shape never changes. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ (i j k l : Fin n) (s t : ℝ),
          ‖γ s i - γ s j‖ / ‖γ s k - γ s l‖ = ‖γ t i - γ t j‖ / ‖γ t k - γ t l‖

-- @@ Proof
lemma ratio_similar {n : ℕ} (x y : Fin n → Plane) (h : SimilarConfig x y)
    (i j k l : Fin n) :
    ‖y i - y j‖ / ‖y k - y l‖ = ‖x i - x j‖ / ‖x k - x l‖ := by
  obtain ⟨a, R, b, ha, hy⟩ := h
  have key : ∀ p q, ‖y p - y q‖ = |a| * ‖x p - x q‖ := by
    intro p q
    rw [hy p, hy q, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub R, norm_smul,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  rw [key, key, mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

theorem main : Hypothesis → Result := by
  intro H n m hm γ hγ hcc i j k l s t
  obtain ⟨S, hSfin, hS⟩ := H n m hm
  by_cases hkl : k = l
  · subst hkl
    simp
  set f : ℝ → ℝ := fun u => ‖γ u i - γ u j‖ / ‖γ u k - γ u l‖ with hf
  have hF : Set.range f ⊆
      (fun y : Fin n → Plane => ‖y i - y j‖ / ‖y k - y l‖) '' S := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨y, hyS, hsim⟩ := hS (γ u) (hcc u)
    exact ⟨y, hyS, (ratio_similar y (γ u) hsim i j k l).symm⟩
  have hcont : Continuous f := by
    have hc : ∀ p q : Fin n, Continuous fun u => ‖γ u p - γ u q‖ := fun p q =>
      (((continuous_apply p).comp hγ).sub ((continuous_apply q).comp hγ)).norm
    rw [hf]
    refine (hc i j).div (hc k l) ?_
    intro u h
    have hinj := (hcc u).1
    rw [norm_eq_zero, sub_eq_zero] at h
    exact hkl (hinj h)
  by_contra hne
  have hivt := intermediate_value_uIcc (a := s) (b := t) hcont.continuousOn
  have hsub : Set.uIcc (f s) (f t) ⊆
      (fun y : Fin n → Plane => ‖y i - y j‖ / ‖y k - y l‖) '' S := by
    intro z hz
    obtain ⟨u, -, hu⟩ := hivt hz
    exact hF ⟨u, hu⟩
  have hinf : (Set.uIcc (f s) (f t)).Infinite := Set.Icc_infinite (inf_lt_sup.mpr hne)
  exact hinf ((hSfin.image _).subset hsub)
