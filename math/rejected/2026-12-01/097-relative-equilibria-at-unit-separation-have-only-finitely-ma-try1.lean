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
/-- `x` is a central configuration for the masses `m` with multiplier `lam`. -/
def IsCentralConfigurationWith {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (lam : ℝ) :
    Prop :=
  Function.Injective x ∧
    ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)

/-- For positive masses, once two chosen bodies are at unit distance, only finitely many
multipliers (equivalently, angular velocities `ω` with `ω ^ 2 = -lam`) occur. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → ∀ i0 j0 : Fin n,
    {lam : ℝ | ∃ x : Fin n → Plane,
        IsCentralConfigurationWith m x lam ∧ ‖x i0 - x j0‖ = 1}.Finite

-- @@ Proof
def forceOn {n : ℕ} (m : Fin n → ℝ) (y : Fin n → Plane) (i : Fin n) : Plane :=
  ∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i)

def ccScalars {n : ℕ} (m : Fin n → ℝ) (y : Fin n → Plane) : Set ℝ :=
  {c | (∀ i, forceOn m y i = c • (y i - centerOfMass m y)) ∧
        ∃ i, y i ≠ centerOfMass m y}

lemma ccScalars_subsingleton {n : ℕ} (m : Fin n → ℝ) (y : Fin n → Plane) :
    (ccScalars m y).Subsingleton := by
  intro c1 h1 c2 h2
  rw [ccScalars, Set.mem_setOf_eq] at h1 h2
  obtain ⟨h1, i, hi⟩ := h1
  obtain ⟨h2, -⟩ := h2
  have hw : y i - centerOfMass m y ≠ 0 := sub_ne_zero.mpr hi
  exact smul_left_injective ℝ hw ((h1 i).symm.trans (h2 i))

theorem main : Hypothesis → Result := by
  intro hH n m hm i0 j0
  obtain ⟨S, hS, hSx⟩ := hH n m hm
  have hM : (∑ i, m i) ≠ 0 :=
    (Finset.sum_pos (fun i _ => hm i) ⟨i0, Finset.mem_univ i0⟩).ne'
  have hT : (⋃ y ∈ S, (fun c : ℝ => c * ‖y i0 - y j0‖ ^ 3) '' ccScalars m y).Finite :=
    hS.biUnion fun y _ => (ccScalars_subsingleton m y).finite.image _
  refine hT.subset ?_
  rintro lam ⟨x, ⟨hinj, hx⟩, hnorm⟩
  have hcc : IsCentralConfiguration m x := by
    unfold IsCentralConfiguration
    exact ⟨hinj, lam, hx⟩
  obtain ⟨y, hyS, a, R, b, ha, hxy⟩ := hSx x hcc
  have hsub : ∀ j i, x j - x i = a • R (y j - y i) := by
    intro j i
    rw [hxy j, hxy i, map_sub, smul_sub]
    abel
  have hnorm' : ∀ j i, ‖x j - x i‖ = |a| * ‖y j - y i‖ := by
    intro j i
    rw [hsub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  have hcm : centerOfMass m x = a • R (centerOfMass m y) + b := by
    have h1 : ∑ i, m i • x i = a • R (∑ i, m i • y i) + (∑ i, m i) • b := by
      rw [map_sum, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hxy i, map_smul, smul_add, smul_comm (m i) a]
    unfold centerOfMass
    rw [h1, smul_add, smul_smul (∑ i, m i)⁻¹ (∑ i, m i) b, inv_mul_cancel₀ hM, one_smul,
      map_smul, smul_comm (∑ i, m i)⁻¹ a]
  have hdist : |a| * ‖y i0 - y j0‖ = 1 := (hnorm' i0 j0).symm.trans hnorm
  have hyne : y i0 ≠ y j0 := by
    intro h
    rw [h, sub_self, norm_zero, mul_zero] at hdist
    exact zero_ne_one hdist
  have hex : ∃ i, y i ≠ centerOfMass m y := by
    by_contra hcon
    push_neg at hcon
    exact hyne ((hcon i0).trans (hcon j0).symm)
  have hpow : |a| ^ 3 ≠ 0 := pow_ne_zero 3 (abs_ne_zero.mpr ha)
  have hF : ∀ i, forceOn m y i = (lam * |a| ^ 3) • (y i - centerOfMass m y) := by
    intro i
    have h := hx i
    have hL : ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = (a / |a| ^ 3) • R (forceOn m y i) := by
      unfold forceOn
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsub j i, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, map_smul,
        smul_smul, smul_smul]
      congr 1
      ring
    have hR : x i - centerOfMass m x = a • R (y i - centerOfMass m y) := by
      rw [hcm, hxy i, map_sub, smul_sub]
      abel
    rw [hL, hR, smul_smul] at h
    apply R.injective
    rw [map_smul]
    have h2 := congrArg (fun v => (|a| ^ 3 / a) • v) h
    simp only [smul_smul] at h2
    have e1 : |a| ^ 3 / a * (a / |a| ^ 3) = 1 := by
      rw [div_mul_div_comm, mul_comm (|a| ^ 3) a]
      exact div_self (mul_ne_zero ha hpow)
    rw [e1, one_smul] at h2
    rw [h2]
    congr 1
    rw [div_mul_eq_mul_div, div_eq_iff ha]
    ring
  have hmem : lam * |a| ^ 3 ∈ ccScalars m y := by
    rw [ccScalars, Set.mem_setOf_eq]
    exact ⟨hF, hex⟩
  refine Set.mem_biUnion hyS ⟨lam * |a| ^ 3, hmem, ?_⟩
  show lam * |a| ^ 3 * ‖y i0 - y j0‖ ^ 3 = lam
  rw [mul_assoc, ← mul_pow, hdist, one_pow, mul_one]
