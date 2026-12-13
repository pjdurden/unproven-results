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
/-- Ratio of the mutual distance of bodies `i, j` to that of bodies `k, l`. -/
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- Shape rigidity: along any continuous family of planar central configurations
(fixed positive masses), every ratio of mutual distances is constant. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ (i j k l : Fin n) (s t : ℝ),
          distRatio (γ s) i j k l = distRatio (γ t) i j k l

-- @@ Proof
lemma norm_sim {n : ℕ} {x y : Fin n → Plane} (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (b : Plane) (h : ∀ i, y i = a • R (x i) + b) (i j : Fin n) :
    ‖y i - y j‖ = |a| * ‖x i - x j‖ := by
  rw [h i, h j, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

lemma distRatio_sim {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig x y)
    (i j k l : Fin n) : distRatio y i j k l = distRatio x i j k l := by
  obtain ⟨a, R, b, ha, hy⟩ := h
  unfold distRatio
  rw [norm_sim a R b hy, norm_sim a R b hy]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr ha)

theorem main : Hypothesis → Result := by
  intro H n m hm γ hγ hCC i j k l s t
  by_cases hkl : k = l
  · subst hkl
    simp [distRatio]
  obtain ⟨S, hS, hSx⟩ := H n m hm
  set V : Set ℝ :=
    {v : ℝ | ∃ x, IsCentralConfiguration m x ∧ v = distRatio x i j k l} with hVdef
  have hV : V.Finite := by
    refine (hS.image (fun y => distRatio y i j k l)).subset ?_
    rintro v ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hsim⟩ := hSx x hx
    exact ⟨y, hy, (distRatio_sim hsim i j k l).symm⟩
  have hc : ∀ p, Continuous (fun u => γ u p) := fun p => (continuous_apply p).comp hγ
  have hden : ∀ u, ‖γ u k - γ u l‖ ≠ 0 := fun u =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hkl ((hCC u).1 h)))
  have hf : Continuous (fun u => distRatio (γ u) i j k l) := by
    show Continuous (fun u => ‖γ u i - γ u j‖ / ‖γ u k - γ u l‖)
    exact ((hc i).sub (hc j)).norm.div ((hc k).sub (hc l)).norm hden
  have hsub : Set.uIcc (distRatio (γ s) i j k l) (distRatio (γ t) i j k l) ⊆ V := by
    intro v hv
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hf.continuousOn hv
    exact ⟨γ u, hCC u, hu.symm⟩
  by_contra hne
  have hinf : (Set.uIcc (distRatio (γ s) i j k l) (distRatio (γ t) i j k l)).Infinite :=
    Set.Icc_infinite (inf_lt_sup.mpr hne)
  exact hinf (hV.subset hsub)
