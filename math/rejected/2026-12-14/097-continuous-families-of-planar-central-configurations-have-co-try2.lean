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
/-- Rigidity of continuous families: along any continuous path of planar central
configurations for fixed positive masses, all mutual distances at time `t` are a
common positive multiple of those at time `0`, so the shape never changes. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ t, ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖γ t i - γ t j‖ = c * ‖γ 0 i - γ 0 j‖

-- @@ Proof
theorem norm_sub_of_similar {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig y x) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ i j, ‖x i - x j‖ = |a| * ‖y i - y j‖ := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  refine ⟨a, ha, fun i j => ?_⟩
  rw [hx i, hx j]
  have hrw : a • R (y i) + b - (a • R (y j) + b) = a • R (y i - y j) := by
    rw [map_sub, smul_sub]; abel
  rw [hrw, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

theorem ratio_range_finite (hyp : Hypothesis) {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (i j k l : Fin n) :
    {r : ℝ | ∃ x, IsCentralConfiguration m x ∧ r = ‖x i - x j‖ / ‖x k - x l‖}.Finite := by
  obtain ⟨S, hS, hcov⟩ := hyp n m hm
  apply (hS.image (fun y : Fin n → Plane => ‖y i - y j‖ / ‖y k - y l‖)).subset
  rintro r ⟨x, hx, rfl⟩
  obtain ⟨y, hyS, hsim⟩ := hcov x hx
  obtain ⟨a, ha, hd⟩ := norm_sub_of_similar hsim
  refine ⟨y, hyS, ?_⟩
  show ‖y i - y j‖ / ‖y k - y l‖ = ‖x i - x j‖ / ‖x k - x l‖
  rw [hd, hd, mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

theorem const_of_finite_range {f : ℝ → ℝ} (hf : Continuous f)
    (hfin : (Set.range f).Finite) (t : ℝ) : f t = f 0 := by
  by_contra hne
  have hsub : Set.uIcc (f 0) (f t) ⊆ Set.range f := by
    intro y hy
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hf.continuousOn hy
    exact ⟨s, hs⟩
  have hne' : f 0 ≠ f t := fun h => hne h.symm
  have hinf : (Set.uIcc (f 0) (f t)).Infinite := Set.Icc_infinite (inf_lt_sup.mpr hne')
  exact hinf (hfin.subset hsub)

theorem dist_continuous {n : ℕ} {γ : ℝ → (Fin n → Plane)} (hγ : Continuous γ)
    (a b : Fin n) : Continuous (fun s => ‖γ s a - γ s b‖) :=
  (((continuous_apply a).comp hγ).sub ((continuous_apply b).comp hγ)).norm

theorem main : Hypothesis → Result := by
  intro hyp n m hm γ hγ hcc t
  by_cases hpq : ∃ p q : Fin n, p ≠ q
  · obtain ⟨p, q, hne⟩ := hpq
    have hpos : ∀ s, 0 < ‖γ s p - γ s q‖ := by
      intro s
      rw [norm_pos_iff, sub_ne_zero]
      exact fun h => hne ((hcc s).1 h)
    refine ⟨‖γ t p - γ t q‖ / ‖γ 0 p - γ 0 q‖, div_pos (hpos t) (hpos 0), fun i j => ?_⟩
    have hcont : Continuous (fun s => ‖γ s i - γ s j‖ / ‖γ s p - γ s q‖) :=
      Continuous.div (dist_continuous hγ i j) (dist_continuous hγ p q)
        (fun s => (hpos s).ne')
    have hfin : (Set.range (fun s => ‖γ s i - γ s j‖ / ‖γ s p - γ s q‖)).Finite := by
      apply (ratio_range_finite hyp m hm i j p q).subset
      rintro r ⟨s, rfl⟩
      exact ⟨γ s, hcc s, rfl⟩
    have hconst : ‖γ t i - γ t j‖ / ‖γ t p - γ t q‖ = ‖γ 0 i - γ 0 j‖ / ‖γ 0 p - γ 0 q‖ :=
      const_of_finite_range hcont hfin t
    have h0 := hpos 0
    have ht := hpos t
    rw [div_eq_div_iff ht.ne' h0.ne'] at hconst
    rw [div_mul_eq_mul_div, eq_div_iff h0.ne']
    linear_combination hconst
  · have hall : ∀ p q : Fin n, p = q := fun p q => by
      by_contra h
      exact hpq ⟨p, q, h⟩
    refine ⟨1, one_pos, fun i j => ?_⟩
    rw [hall i j]
    simp
