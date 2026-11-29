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
/-- Moment of inertia of the configuration about its center of mass. -/
def inertia {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  ∑ i, m i * ‖x i - centerOfMass m x‖ ^ 2

/-- Kepler-type law: for fixed positive masses, every central configuration with
multiplier `lam` has `lam ^ 2 * I ^ 3` in one finite set of reals. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ K : Set ℝ, K.Finite ∧
      ∀ (x : Fin n → Plane) (lam : ℝ), Function.Injective x →
        (∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
            = lam • (x i - centerOfMass m x)) →
        lam ^ 2 * inertia m x ^ 3 ∈ K

-- @@ Proof
def forceOn {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (i : Fin n) : Plane :=
  ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)

def keplerMu {n : ℕ} (m : Fin n → ℝ) (y : Fin n → Plane) : ℝ :=
  Classical.epsilon (fun μ : ℝ => ∀ i, forceOn m y i = μ • (y i - centerOfMass m y))

def keplerVal {n : ℕ} (m : Fin n → ℝ) (y : Fin n → Plane) : ℝ :=
  keplerMu m y ^ 2 * inertia m y ^ 3

lemma com_sim {n : ℕ} (m : Fin n → ℝ) (hm : ∑ i, m i ≠ 0) (x y : Fin n → Plane) (a : ℝ)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) (hxy : ∀ i, x i = a • R (y i) + b) :
    centerOfMass m x = a • R (centerOfMass m y) + b := by
  unfold centerOfMass
  have h1 : ∑ i, m i • x i = a • R (∑ i, m i • y i) + (∑ i, m i) • b := by
    simp only [hxy, smul_add, Finset.sum_add_distrib, map_sum, map_smul, Finset.smul_sum,
      Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [h1, map_smul, smul_add, smul_comm (∑ i, m i)⁻¹ a,
    smul_smul (∑ i, m i)⁻¹ (∑ i, m i), inv_mul_cancel₀ hm, one_smul]

lemma force_sim {n : ℕ} (m : Fin n → ℝ) (x y : Fin n → Plane) (a : ℝ)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane) (hxy : ∀ i, x i = a • R (y i) + b) (i : Fin n) :
    forceOn m x i = (a / |a| ^ 3) • R (forceOn m y i) := by
  unfold forceOn
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : x j - x i = a • R (y j - y i) := by
    rw [hxy j, hxy i, map_sub, smul_sub]; abel
  rw [h1, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, map_smul, smul_smul,
    smul_smul]
  congr 1
  ring

theorem main : Hypothesis → Result := by
  intro H n m hm
  obtain ⟨S, hS, hSx⟩ := H n m hm
  refine ⟨keplerVal m '' S ∪ {0}, (hS.image _).union (Set.finite_singleton 0), ?_⟩
  intro x lam hinj hcc
  by_cases hI : inertia m x = 0
  · apply Set.mem_union_right
    rw [Set.mem_singleton_iff, hI]
    ring
  apply Set.mem_union_left
  obtain ⟨y, hyS, a, R, b, ha, hxy⟩ := hSx x ⟨hinj, lam, hcc⟩
  refine ⟨y, hyS, ?_⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hI
    unfold inertia
    rw [h, Finset.sum_empty]
  have hsum : ∑ i, m i ≠ 0 := (Finset.sum_pos (fun i _ => hm i) hne).ne'
  have hcom := com_sim m hsum x y a R b hxy
  have hdiff : ∀ i, x i - centerOfMass m x = a • R (y i - centerOfMass m y) := by
    intro i
    rw [hcom, hxy i, map_sub, smul_sub]
    abel
  have hIxy : inertia m x = a ^ 2 * inertia m y := by
    unfold inertia
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdiff i, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hIy : inertia m y ≠ 0 := by
    intro h
    apply hI
    rw [hIxy, h, mul_zero]
  have hIy' := hIy
  unfold inertia at hIy'
  obtain ⟨i0, -, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hIy'
  have hd0 : y i0 - centerOfMass m y ≠ 0 := by
    intro h
    apply hi0
    rw [h, norm_zero]
    ring
  have habs : |a| ^ 3 ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr ha)
  have hc : a / |a| ^ 3 ≠ 0 := div_ne_zero ha habs
  have key : ∀ i, forceOn m y i = (lam * |a| ^ 3) • (y i - centerOfMass m y) := by
    intro i
    apply R.injective
    have h : forceOn m x i = lam • (x i - centerOfMass m x) := hcc i
    rw [force_sim m x y a R b hxy i, hdiff i] at h
    have h2 : (a / |a| ^ 3) • R (forceOn m y i)
        = (a / |a| ^ 3) • R ((lam * |a| ^ 3) • (y i - centerOfMass m y)) := by
      rw [h, map_smul, smul_smul, smul_smul]
      congr 1
      rw [div_mul_eq_mul_div, eq_div_iff habs]
      ring
    rw [← sub_eq_zero, ← smul_sub, smul_eq_zero] at h2
    exact sub_eq_zero.mp (h2.resolve_left hc)
  have hμ : ∀ i, forceOn m y i = keplerMu m y • (y i - centerOfMass m y) :=
    Classical.epsilon_spec
      (p := fun μ : ℝ => ∀ i, forceOn m y i = μ • (y i - centerOfMass m y)) ⟨_, key⟩
  have hμeq : keplerMu m y = lam * |a| ^ 3 := by
    have h := (hμ i0).symm.trans (key i0)
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_right hd0)
  have h6 : |a| ^ 6 = a ^ 6 := by
    have hs := sq_abs a
    calc |a| ^ 6 = (|a| ^ 2) ^ 3 := by ring
      _ = (a ^ 2) ^ 3 := by rw [hs]
      _ = a ^ 6 := by ring
  unfold keplerVal
  rw [hμeq, hIxy]
  linear_combination lam ^ 2 * inertia m y ^ 3 * h6
