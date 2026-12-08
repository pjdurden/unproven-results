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
/-- `x` is a central configuration for the masses `m` with multiplier `lam`. For a rigidly
rotating relative equilibrium with angular speed `ω`, one has `lam = -ω ^ 2`. -/
def IsCCWith {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (lam : ℝ) : Prop :=
  Function.Injective x ∧ ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)

/-- Kepler-type rigidity: for fixed positive masses, the quantity `lam * r ^ 3`, where `r` is
the distance between two bodies of a planar central configuration with multiplier `lam`,
takes only finitely many values. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {c : ℝ | ∃ (x : Fin n → Plane) (lam : ℝ) (i j : Fin n),
        IsCCWith m x lam ∧ c = lam * ‖x i - x j‖ ^ 3}.Finite

-- @@ Proof
lemma com_eq {n : ℕ} (m : Fin n → ℝ) (hm : ∑ i, m i ≠ 0) (x y : Fin n → Plane)
    (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) (hxy : ∀ i, x i = a • R (y i) + b) :
    centerOfMass m x = a • R (centerOfMass m y) + b := by
  unfold centerOfMass
  have h1 : ∑ i, m i • x i = a • R (∑ i, m i • y i) + (∑ i, m i) • b := by
    rw [map_sum, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hxy i, smul_add, map_smul, smul_comm (m i) a]
  rw [h1]
  simp only [map_smul, smul_add, smul_smul, inv_mul_cancel₀ hm, one_smul]
  rw [mul_comm]

lemma lam_unique {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (lam1 lam2 : ℝ)
    (i j : Fin n) (hij : i ≠ j)
    (h1 : IsCCWith m x lam1) (h2 : IsCCWith m x lam2) : lam1 = lam2 := by
  unfold IsCCWith at h1 h2
  obtain ⟨hinj, e1⟩ := h1
  obtain ⟨_, e2⟩ := h2
  have hex : ∃ k, x k - centerOfMass m x ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hij
    apply hinj
    have hi := hc i
    have hj := hc j
    rw [sub_eq_zero] at hi hj
    rw [hi, hj]
  obtain ⟨k, hk⟩ := hex
  have e : lam1 • (x k - centerOfMass m x) = lam2 • (x k - centerOfMass m x) := by
    rw [← e1 k, ← e2 k]
  exact smul_left_injective ℝ hk e

lemma transfer {n : ℕ} (m : Fin n → ℝ) (hm : ∑ i, m i ≠ 0) (x y : Fin n → Plane)
    (a : ℝ) (ha : a ≠ 0) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane)
    (hxy : ∀ i, x i = a • R (y i) + b) (lam : ℝ) (hx : IsCCWith m x lam) :
    IsCCWith m y (lam * |a| ^ 3) := by
  have haa : |a| ≠ 0 := abs_ne_zero.mpr ha
  unfold IsCCWith at hx ⊢
  obtain ⟨hinj, hx⟩ := hx
  have hd : ∀ i j, x j - x i = a • R (y j - y i) := by
    intro i j
    rw [hxy i, hxy j, map_sub, smul_sub]
    abel
  refine ⟨fun i j h => hinj (by rw [hxy i, hxy j, h]), fun i => ?_⟩
  have h := hx i
  have hL : ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
      = (a / |a| ^ 3) •
          R (∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd i j, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, map_smul,
      smul_smul, smul_smul, mul_pow]
    congr 1
    ring
  have hR : x i - centerOfMass m x = a • R (y i - centerOfMass m y) := by
    rw [com_eq m hm x y a R b hxy, hxy i, map_sub, smul_sub]
    abel
  rw [hL, hR] at h
  generalize (∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i)) = L at h ⊢
  generalize y i - centerOfMass m y = w at h ⊢
  have e1 : |a| ^ 3 / a * (a / |a| ^ 3) = 1 := by
    rw [div_mul_div_comm, mul_comm (|a| ^ 3) a]
    exact div_self (mul_ne_zero ha (pow_ne_zero 3 haa))
  apply R.injective
  rw [map_smul]
  calc R L = (|a| ^ 3 / a * (a / |a| ^ 3)) • R L := by rw [e1, one_smul]
    _ = (|a| ^ 3 / a) • ((a / |a| ^ 3) • R L) := by rw [smul_smul]
    _ = (|a| ^ 3 / a) • (lam • a • R w) := by rw [h]
    _ = (|a| ^ 3 / a * lam * a) • R w := by rw [mul_smul, mul_smul]
    _ = (lam * |a| ^ 3) • R w := by
        congr 1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff ha]
        ring

theorem main : Hypothesis → Result := by
  intro hyp n m hm
  obtain ⟨S, hSfin, hS⟩ := hyp n m hm
  have hfin : ∀ y : Fin n → Plane, ∀ i j : Fin n,
      {c : ℝ | ∃ lam, IsCCWith m y lam ∧ c = lam * ‖y i - y j‖ ^ 3}.Finite := by
    intro y i j
    apply Set.Subsingleton.finite
    rintro c1 ⟨l1, h1, rfl⟩ c2 ⟨l2, h2, rfl⟩
    by_cases hij : i = j
    · subst hij
      simp
    · rw [lam_unique m y l1 l2 i j hij h1 h2]
  have hT : (⋃ y ∈ S, ⋃ i : Fin n, ⋃ j : Fin n,
      {c : ℝ | ∃ lam, IsCCWith m y lam ∧ c = lam * ‖y i - y j‖ ^ 3}).Finite :=
    hSfin.biUnion fun y _ => Set.finite_iUnion fun i => Set.finite_iUnion fun j => hfin y i j
  apply hT.subset
  rintro c ⟨x, lam, i, j, hx, rfl⟩
  have hx' := hx
  unfold IsCCWith at hx'
  obtain ⟨hinj, hEq⟩ := hx'
  obtain ⟨y, hyS, a, R, b, ha, hxy⟩ :=
    hS x (by unfold IsCentralConfiguration; exact ⟨hinj, lam, hEq⟩)
  have hsum : ∑ k, m k ≠ 0 :=
    (Finset.sum_pos (fun k _ => hm k) ⟨i, Finset.mem_univ _⟩).ne'
  have hy := transfer m hsum x y a ha R b hxy lam hx
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  refine ⟨y, hyS, i, j, lam * |a| ^ 3, hy, ?_⟩
  have hxij : x i - x j = a • R (y i - y j) := by
    rw [hxy i, hxy j, map_sub, smul_sub]
    abel
  rw [hxij, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, mul_pow]
  ring
