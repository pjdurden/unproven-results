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
/-- For any `n + 2 ≥ 2` positive masses, the quantity `λ · ‖x 0 - x 1‖ ^ 3`, where `λ` is
the multiplier of a planar central configuration `x`, takes only finitely many values. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin (n + 2) → ℝ), (∀ i, 0 < m i) →
    {v : ℝ | ∃ (x : Fin (n + 2) → Plane) (lam : ℝ), Function.Injective x ∧
      (∀ i : Fin (n + 2),
        ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
          = lam • (x i - centerOfMass m x)) ∧
      v = lam * ‖x 0 - x 1‖ ^ 3}.Finite

-- @@ Proof
def IsMult {n : ℕ} (m : Fin n → ℝ) (z : Fin n → Plane) (μ : ℝ) : Prop :=
  ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, (m j / ‖z j - z i‖ ^ 3) • (z j - z i)
    = μ • (z i - centerOfMass m z)

lemma diff_eq {n : ℕ} (z y : Fin n → Plane) (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane)
    (hy : ∀ i, y i = a • R (z i) + b) (i j : Fin n) :
    y j - y i = a • R (z j - z i) := by
  rw [hy i, hy j, map_sub, smul_sub]; abel

lemma norm_diff_eq {n : ℕ} (z y : Fin n → Plane) (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane)
    (hy : ∀ i, y i = a • R (z i) + b) (i j : Fin n) :
    ‖y j - y i‖ = |a| * ‖z j - z i‖ := by
  rw [diff_eq z y a R b hy i j, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]

lemma com_eq {n : ℕ} (m : Fin n → ℝ) (hM : (∑ i, m i) ≠ 0) (z y : Fin n → Plane) (a : ℝ)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) (hy : ∀ i, y i = a • R (z i) + b) :
    centerOfMass m y = a • R (centerOfMass m z) + b := by
  have h1 : ∑ i, m i • y i = a • R (∑ i, m i • z i) + (∑ i, m i) • b := by
    rw [map_sum, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy i, map_smul, smul_add, smul_comm (m i) a]
  unfold centerOfMass
  rw [h1, smul_add, smul_smul (∑ i, m i)⁻¹ (∑ i, m i) b, inv_mul_cancel₀ hM, one_smul,
    map_smul, smul_comm (∑ i, m i)⁻¹ a]

lemma key_div (A r c : ℝ) (hA : A ≠ 0) : A * (c / (A * r)) = c / r := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  calc A * (c * (A⁻¹ * r⁻¹)) = (A * A⁻¹) * (c * r⁻¹) := by ring
    _ = c * r⁻¹ := by rw [mul_inv_cancel₀ hA, one_mul]

lemma transfer {n : ℕ} (m : Fin n → ℝ) (hM : (∑ i, m i) ≠ 0) (z y : Fin n → Plane) (a : ℝ)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) (ha : a ≠ 0)
    (hy : ∀ i, y i = a • R (z i) + b) (lam : ℝ) (hlam : IsMult m y lam) :
    IsMult m z (lam * |a| ^ 3) := by
  unfold IsMult at hlam ⊢
  intro i
  have ha3 : |a| ^ 3 ≠ 0 := pow_ne_zero 3 (abs_ne_zero.mpr ha)
  have hL : (|a| ^ 3) • (∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i))
      = a • R (∑ j ∈ Finset.univ.erase i, (m j / ‖z j - z i‖ ^ 3) • (z j - z i)) := by
    rw [map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : |a| ^ 3 * (m j / (|a| * ‖z j - z i‖) ^ 3) = m j / ‖z j - z i‖ ^ 3 := by
      rw [mul_pow]; exact key_div _ _ _ ha3
    rw [norm_diff_eq z y a R b hy i j, diff_eq z y a R b hy i j, map_smul]
    simp only [smul_smul]
    congr 1
    linear_combination a * hk
  have hyi := hlam i
  rw [com_eq m hM z y a R b hy] at hyi
  have hd' : y i - (a • R (centerOfMass m z) + b) = a • R (z i - centerOfMass m z) := by
    rw [hy i, map_sub, smul_sub]; abel
  rw [hd'] at hyi
  have h2 : a • R (∑ j ∈ Finset.univ.erase i, (m j / ‖z j - z i‖ ^ 3) • (z j - z i))
      = a • R ((lam * |a| ^ 3) • (z i - centerOfMass m z)) := by
    rw [← hL, hyi, map_smul]
    simp only [smul_smul]
    congr 1
    ring
  exact R.injective ((smul_right_inj ha).mp h2)

lemma mult_unique {n : ℕ} (m : Fin n → ℝ) (z : Fin n → Plane) (k : Fin n)
    (hk : z k ≠ centerOfMass m z) {μ₁ μ₂ : ℝ} (h₁ : IsMult m z μ₁) (h₂ : IsMult m z μ₂) :
    μ₁ = μ₂ := by
  have e : (μ₁ - μ₂) • (z k - centerOfMass m z) = 0 := by
    rw [sub_smul, ← h₁ k, ← h₂ k, sub_self]
  rcases smul_eq_zero.mp e with h | h
  · exact sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) hk

def F {n : ℕ} (m : Fin (n + 2) → ℝ) (z : Fin (n + 2) → Plane) : Set ℝ :=
  {v | ∃ μ, IsMult m z μ ∧ v = μ * ‖z 0 - z 1‖ ^ 3}

lemma F_subsingleton {n : ℕ} (m : Fin (n + 2) → ℝ) (z : Fin (n + 2) → Plane) :
    (F m z).Subsingleton := by
  rintro v₁ ⟨μ₁, h₁, rfl⟩ v₂ ⟨μ₂, h₂, rfl⟩
  by_cases h01 : z 0 = z 1
  · simp [h01]
  · by_cases hc0 : z 0 = centerOfMass m z
    · have hc1 : z 1 ≠ centerOfMass m z := fun h => h01 (hc0.trans h.symm)
      rw [mult_unique m z 1 hc1 h₁ h₂]
    · rw [mult_unique m z 0 hc0 h₁ h₂]

theorem main : Hypothesis → Result := by
  intro H n m hm
  obtain ⟨S, hSfin, hS⟩ := H (n + 2) m hm
  have hM : (∑ i, m i) ≠ 0 :=
    (Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty).ne'
  refine (hSfin.biUnion (fun z _ => (F_subsingleton m z).finite)).subset ?_
  rintro v ⟨x, lam, hinj, hlam, rfl⟩
  obtain ⟨z, hzS, a, R, b, ha, hx⟩ := hS x ⟨hinj, lam, hlam⟩
  refine Set.mem_biUnion hzS ?_
  show ∃ μ, IsMult m z μ ∧ lam * ‖x 0 - x 1‖ ^ 3 = μ * ‖z 0 - z 1‖ ^ 3
  refine ⟨lam * |a| ^ 3, transfer m hM z x a R b ha hx lam hlam, ?_⟩
  rw [norm_diff_eq z x a R b hx 1 0, mul_pow]
  ring
