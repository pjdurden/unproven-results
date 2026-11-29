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
/-- The ratio of the distance between bodies `i, j` to the distance between bodies `k, l`. -/
def distRatio {n : ℕ} (i j k l : Fin n) (x : Fin n → Plane) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- Rigidity of central configurations: along any continuous family of central
configurations, every ratio of mutual distances is constant. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
      ∀ i j k l : Fin n, k ≠ l → ∀ s t : ℝ,
        distRatio i j k l (γ s) = distRatio i j k l (γ t)

-- @@ Proof
lemma distRatio_similar {n : ℕ} (i j k l : Fin n) {x y : Fin n → Plane}
    (h : SimilarConfig y x) : distRatio i j k l x = distRatio i j k l y := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  have key : ∀ p q : Fin n, ‖x p - x q‖ = |a| * ‖y p - y q‖ := by
    intro p q
    rw [hx p, hx q, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub R, norm_smul,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  unfold distRatio
  rw [key, key, mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

theorem main : Hypothesis → Result := by
  intro hH n m hm γ hγ hcc i j k l hkl s t
  obtain ⟨S, hSfin, hS⟩ := hH n m hm
  have hTfin : (distRatio i j k l '' S).Finite := hSfin.image _
  have : Finite ↥(distRatio i j k l '' S) := hTfin.to_subtype
  have hmaps : Set.MapsTo (fun u => distRatio i j k l (γ u)) Set.univ
      (distRatio i j k l '' S) := by
    intro u _
    obtain ⟨y, hyS, hy⟩ := hS (γ u) (hcc u)
    exact ⟨y, hyS, (distRatio_similar i j k l hy).symm⟩
  have hc : ∀ p, Continuous (fun u => γ u p) := fun p => (continuous_apply p).comp hγ
  have hne : ∀ u : ℝ, ‖γ u k - γ u l‖ ≠ 0 := by
    intro u
    have h1 : γ u k ≠ γ u l := fun h => hkl ((hcc u).1 h)
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr h1)).ne'
  have hcont : Continuous (fun u => distRatio i j k l (γ u)) := by
    unfold distRatio
    exact Continuous.div (((hc i).sub (hc j)).norm) (((hc k).sub (hc l)).norm) hne
  have hg : Continuous (fun u => (⟨distRatio i j k l (γ u), hmaps (Set.mem_univ u)⟩ :
      ↥(distRatio i j k l '' S))) := hcont.subtype_mk _
  have h : (⟨distRatio i j k l (γ s), hmaps (Set.mem_univ s)⟩ : ↥(distRatio i j k l '' S))
      = ⟨distRatio i j k l (γ t), hmaps (Set.mem_univ t)⟩ :=
    PreconnectedSpace.constant inferInstance hg
  exact congrArg Subtype.val h
