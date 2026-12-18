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
/-- The table of all ratios of mutual distances of a configuration. -/
def distRatio {n : ℕ} (x : Fin n → Plane) (i j k l : Fin n) : ℝ :=
  ‖x i - x j‖ / ‖x k - x l‖

/-- Rigidity: for positive masses, any continuous motion through central
configurations keeps every ratio of mutual distances constant. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ γ : ℝ → (Fin n → Plane), Continuous γ →
      (∀ t, IsCentralConfiguration m (γ t)) →
        ∀ s t, distRatio (γ s) = distRatio (γ t)

-- @@ Proof
lemma distRatio_similar {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig y x) :
    distRatio y = distRatio x := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  have key : ∀ p q : Fin n, ‖x p - x q‖ = |a| * ‖y p - y q‖ := by
    intro p q
    have e : x p - x q = a • R (y p - y q) := by
      rw [hx p, hx q, map_sub, smul_sub]
      abel
    rw [e, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  have ha' : |a| ≠ 0 := abs_ne_zero.mpr ha
  funext i j k l
  simp only [distRatio]
  rw [key i j, key k l, mul_div_mul_left _ _ ha']

lemma const_of_finite_range {f : ℝ → ℝ} (hf : Continuous f)
    (hfin : (Set.range f).Finite) (s t : ℝ) : f s = f t := by
  have hc : IsPreconnected (Set.range f) := isPreconnected_range hf
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Set.Icc_infinite h) (hfin.subset (hc.Icc_subset ⟨s, rfl⟩ ⟨t, rfl⟩))
  · exact (Set.Icc_infinite h) (hfin.subset (hc.Icc_subset ⟨t, rfl⟩ ⟨s, rfl⟩))

theorem main : Hypothesis → Result := by
  intro hH n m hm γ hγ hCC s t
  obtain ⟨S, hS, hSim⟩ := hH n m hm
  have hfinT : {d : Fin n → Fin n → Fin n → Fin n → ℝ |
      ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧ d = distRatio x}.Finite := by
    apply (hS.image distRatio).subset
    rintro d ⟨x, hx, rfl⟩
    obtain ⟨y, hyS, hy⟩ := hSim x hx
    exact ⟨y, hyS, distRatio_similar hy⟩
  funext i j k l
  by_cases hkl : k = l
  · subst hkl
    simp [distRatio]
  · have hcont : Continuous (fun u => distRatio (γ u) i j k l) := by
      show Continuous (fun u => ‖γ u i - γ u j‖ / ‖γ u k - γ u l‖)
      have hi : Continuous fun u => γ u i := (continuous_apply i).comp hγ
      have hj : Continuous fun u => γ u j := (continuous_apply j).comp hγ
      have hk : Continuous fun u => γ u k := (continuous_apply k).comp hγ
      have hl : Continuous fun u => γ u l := (continuous_apply l).comp hγ
      refine Continuous.div (hi.sub hj).norm (hk.sub hl).norm ?_
      intro u
      have hne : γ u k - γ u l ≠ 0 :=
        sub_ne_zero.mpr (fun h => hkl ((hCC u).1 h))
      have hn : ‖γ u k - γ u l‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      exact hn
    have hfin : (Set.range fun u => distRatio (γ u) i j k l).Finite := by
      apply (hfinT.image (fun d => d i j k l)).subset
      rintro r ⟨u, rfl⟩
      exact ⟨distRatio (γ u), ⟨γ u, hCC u, rfl⟩, rfl⟩
    exact const_of_finite_range hcont hfin s t
