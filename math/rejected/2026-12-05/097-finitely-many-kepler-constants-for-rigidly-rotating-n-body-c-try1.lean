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
/-- The set of "Kepler constants" `lam * ‖x 1 - x 0‖ ^ 3` realized by planar central
configurations of `n + 2` bodies with masses `m`. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin (n + 2) → ℝ), (∀ i, 0 < m i) →
    {c : ℝ | ∃ (x : Fin (n + 2) → Plane) (lam : ℝ), Function.Injective x ∧
      (∀ i : Fin (n + 2), ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)) ∧
      c = lam * ‖x 1 - x 0‖ ^ 3}.Finite

-- @@ Proof
def ccVals {n : ℕ} (m : Fin (n + 2) → ℝ) (y : Fin (n + 2) → Plane) : Set ℝ :=
  {c : ℝ | ∃ lam : ℝ, Function.Injective y ∧
    (∀ i : Fin (n + 2), ∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i)
        = lam • (y i - centerOfMass m y)) ∧
    c = lam * ‖y 1 - y 0‖ ^ 3}

lemma sim_sub (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b u v : Plane) :
    (a • R u + b) - (a • R v + b) = a • R (u - v) := by
  rw [map_sub, smul_sub]; abel

lemma com_similar {n : ℕ} (m : Fin n → ℝ) (hM : (∑ i, m i) ≠ 0) (y : Fin n → Plane)
    (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) :
    centerOfMass m (fun i => a • R (y i) + b) = a • R (centerOfMass m y) + b := by
  simp only [centerOfMass]
  have h1 : ∑ i, m i • (a • R (y i) + b) = a • R (∑ i, m i • y i) + (∑ i, m i) • b := by
    rw [map_sum, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_add, smul_comm (m i) a (R (y i))]
  rw [h1, smul_add, smul_smul (∑ i, m i)⁻¹ (∑ i, m i) b, inv_mul_cancel₀ hM, one_smul,
    map_smul, smul_comm a (∑ i, m i)⁻¹ (R (∑ i, m i • y i))]

lemma cc_pullback {n : ℕ} (m : Fin n → ℝ) (hM : (∑ i, m i) ≠ 0) (x y : Fin n → Plane)
    (a : ℝ) (ha : a ≠ 0) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane)
    (hxy : ∀ i, x i = a • R (y i) + b) (lam : ℝ)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i)
        = (lam * |a| ^ 3) • (y i - centerOfMass m y) := by
  have hx : x = fun k => a • R (y k) + b := funext hxy
  have hcom : centerOfMass m x = a • R (centerOfMass m y) + b := by
    rw [hx]; exact com_similar m hM y a R b
  have hd : ∀ j k, x j - x k = a • R (y j - y k) := by
    intro j k; rw [hxy j, hxy k, sim_sub]
  have hn : ∀ j k, ‖x j - x k‖ = |a| * ‖y j - y k‖ := by
    intro j k; rw [hd, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  have hc : x i - centerOfMass m x = a • R (y i - centerOfMass m y) := by
    rw [hcom, hxy i, sim_sub]
  have hLHS : ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
      = (a / |a| ^ 3) • R (∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn, hd, map_smul, smul_smul, smul_smul]
    congr 1
    rw [mul_pow]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have key := h i
  rw [hLHS, hc, smul_smul] at key
  have hA : (a / |a| ^ 3) ≠ 0 := div_ne_zero ha (pow_ne_zero _ (abs_ne_zero.mpr ha))
  apply R.injective
  rw [map_smul]
  have := congrArg (fun w => (a / |a| ^ 3)⁻¹ • w) key
  simp only [smul_smul, inv_mul_cancel₀ hA, one_smul] at this
  rw [this]
  congr 1
  rw [inv_div, div_mul_eq_mul_div, div_eq_iff ha]
  ring

lemma lam_unique {n : ℕ} (m : Fin (n + 2) → ℝ) (y : Fin (n + 2) → Plane)
    (hy : Function.Injective y) (l1 l2 : ℝ)
    (h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i)
        = l1 • (y i - centerOfMass m y))
    (h2 : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / ‖y j - y i‖ ^ 3) • (y j - y i)
        = l2 • (y i - centerOfMass m y)) : l1 = l2 := by
  have h01 : y 0 ≠ y 1 := by
    intro h
    first
      | exact absurd (hy h) zero_ne_one
      | exact absurd (hy h) (by simp)
  have hex : ∃ i, y i - centerOfMass m y ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply h01
    have a0 := hcon 0
    have a1 := hcon 1
    rw [sub_eq_zero] at a0 a1
    rw [a0, a1]
  obtain ⟨i, hi⟩ := hex
  have e := (h1 i).symm.trans (h2 i)
  exact smul_left_injective ℝ hi e

theorem main : Hypothesis → Result := by
  intro hH n m hm
  obtain ⟨S, hS, hcov⟩ := hH (n + 2) m hm
  have hM : (∑ i, m i) ≠ 0 := (Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty).ne'
  have hT : ∀ y, (ccVals m y).Subsingleton := by
    intro y c hc c' hc'
    simp only [ccVals, Set.mem_setOf_eq] at hc hc'
    obtain ⟨l1, hy, h1, rfl⟩ := hc
    obtain ⟨l2, -, h2, rfl⟩ := hc'
    rw [lam_unique m y hy l1 l2 h1 h2]
  apply (hS.biUnion fun y _ => (hT y).finite).subset
  rintro c ⟨x, lam, hinj, hlam, rfl⟩
  obtain ⟨y, hyS, a, R, b, ha, hxy⟩ := hcov x ⟨hinj, lam, hlam⟩
  refine Set.mem_biUnion hyS ?_
  simp only [ccVals, Set.mem_setOf_eq]
  refine ⟨lam * |a| ^ 3, ?_, fun i => cc_pullback m hM x y a ha R b hxy lam hlam i, ?_⟩
  · intro i j hij
    apply hinj
    rw [hxy i, hxy j, hij]
  · rw [hxy 1, hxy 0, sim_sub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
      mul_pow]
    ring
