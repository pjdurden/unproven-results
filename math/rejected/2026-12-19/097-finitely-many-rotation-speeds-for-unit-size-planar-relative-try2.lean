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
/-- Mass-weighted size of a configuration: `∑ᵢ ∑ⱼ mᵢ mⱼ |xᵢ - xⱼ|²`
(twice the total mass times the moment of inertia about the center of mass). -/
def pairInertia {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j, m i * m j * ‖x i - x j‖ ^ 2

/-- For fixed positive masses, the scale-free quantity `lam² · P(x)³` (equivalently
`ω⁴ · size⁶` for the rigidly rotating relative equilibrium) takes only finitely many
values over all planar central configurations. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ V : Set ℝ, V.Finite ∧
      ∀ (x : Fin n → Plane) (lam : ℝ), Function.Injective x →
        (∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
            = lam • (x i - centerOfMass m x)) →
        lam ^ 2 * pairInertia m x ^ 3 ∈ V

-- @@ Proof
/-- The central configuration equation with a prescribed constant. -/
def CCEq {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (lam : ℝ) : Prop :=
  ∀ i : Fin n,
    ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
      = lam • (x i - centerOfMass m x)

lemma value_subsingleton {n : ℕ} (m : Fin n → ℝ) (y : Fin n → Plane) :
    Set.Subsingleton {v : ℝ | ∃ μ, CCEq m y μ ∧ v = μ ^ 2 * pairInertia m y ^ 3} := by
  rintro v ⟨μ₁, h₁, rfl⟩ w ⟨μ₂, h₂, rfl⟩
  by_cases hP : pairInertia m y = 0
  · simp [hP]
  · have hex : ∃ k, y k - centerOfMass m y ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hP
      unfold pairInertia
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      have hij : y i - y j = 0 := by
        calc y i - y j = (y i - centerOfMass m y) - (y j - centerOfMass m y) := by abel
          _ = 0 := by simp [hcon i, hcon j]
      simp [hij]
    obtain ⟨k, hk⟩ := hex
    have e : μ₁ • (y k - centerOfMass m y) = μ₂ • (y k - centerOfMass m y) := by
      rw [← h₁ k, ← h₂ k]
    have e2 : (μ₁ - μ₂) • (y k - centerOfMass m y) = 0 := by
      rw [sub_smul, e, sub_self]
    rcases smul_eq_zero.mp e2 with h | h
    · rw [sub_eq_zero.mp h]
    · exact absurd h hk

lemma cc_transfer {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (x y : Fin n → Plane) (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) (ha : a ≠ 0)
    (hxy : ∀ i, x i = a • R (y i) + b) (lam : ℝ) (hx : CCEq m x lam) :
    CCEq m y (lam * |a| ^ 3) ∧ pairInertia m x = a ^ 2 * pairInertia m y := by
  have hdiff : ∀ i j, x i - x j = a • R (y i - y j) := by
    intro i j
    rw [hxy i, hxy j, map_sub, smul_sub]
    abel
  have hnorm : ∀ i j, ‖x i - x j‖ = |a| * ‖y i - y j‖ := by
    intro i j
    rw [hdiff, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  constructor
  · intro i
    have hsum : 0 < ∑ j, m j :=
      Finset.sum_pos (fun j _ => hm j) ⟨i, Finset.mem_univ _⟩
    have h1 : ∑ j, m j • (a • R (y j) + b)
        = a • R (∑ j, m j • y j) + (∑ j, m j) • b := by
      rw [map_sum, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_add, smul_comm (m j) a]
    have hcom : centerOfMass m x = a • R (centerOfMass m y) + b := by
      simp only [centerOfMass]
      simp_rw [hxy]
      rw [h1, smul_add, smul_smul (∑ j, m j)⁻¹ (∑ j, m j), inv_mul_cancel₀ hsum.ne',
        one_smul, map_smul, smul_comm a]
    have hwi : x i - centerOfMass m x = a • R (y i - centerOfMass m y) := by
      rw [hcom, hxy i, map_sub, smul_sub]
      abel
    have hL : ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = (a / |a| ^ 3) •
            R (∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hnorm, hdiff, map_smul, smul_smul, smul_smul]
      congr 1
      rw [mul_pow]
      ring
    have key := hx i
    rw [hL, hwi] at key
    have hk : a / |a| ^ 3 ≠ 0 := div_ne_zero ha (pow_ne_zero _ (abs_ne_zero.mpr ha))
    have habs : |a| ≠ 0 := abs_ne_zero.mpr ha
    apply R.injective
    rw [map_smul]
    have h2 := congrArg (fun v => (a / |a| ^ 3)⁻¹ • v) key
    simp only [smul_smul, inv_mul_cancel₀ hk, one_smul] at h2
    rw [h2]
    congr 1
    rw [inv_div]
    field_simp
    try ring
  · simp only [pairInertia, hnorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, sq_abs]
    ring

theorem main : Hypothesis → Result := by
  intro H n m hm
  obtain ⟨S, hS, hcov⟩ := H n m hm
  refine ⟨⋃ y ∈ S, {v : ℝ | ∃ μ, CCEq m y μ ∧ v = μ ^ 2 * pairInertia m y ^ 3}, ?_, ?_⟩
  · exact hS.biUnion fun y _ => (value_subsingleton m y).finite
  · intro x lam hinj hx
    obtain ⟨y, hyS, a, R, b, ha, hxy⟩ := hcov x ⟨hinj, lam, hx⟩
    obtain ⟨hy, hP⟩ := cc_transfer m hm x y a R b ha hxy lam hx
    refine Set.mem_biUnion hyS ⟨lam * |a| ^ 3, hy, ?_⟩
    rw [hP]
    have h6 : |a| ^ 6 = a ^ 6 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    calc lam ^ 2 * (a ^ 2 * pairInertia m y) ^ 3
        = lam ^ 2 * a ^ 6 * pairInertia m y ^ 3 := by ring
      _ = lam ^ 2 * |a| ^ 6 * pairInertia m y ^ 3 := by rw [h6]
      _ = (lam * |a| ^ 3) ^ 2 * pairInertia m y ^ 3 := by ring
