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
/-- Newtonian potential (ordered pairs, diagonal terms vanish). -/
def potential {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j, m i * m j / ‖x i - x j‖

/-- Mutual moment of inertia (ordered pairs). -/
def inertiaPairs {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j, m i * m j * ‖x i - x j‖ ^ 2

/-- Scale invariant normalized energy `U^2 * J`. -/
def shapeEnergy {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : ℝ :=
  potential m x ^ 2 * inertiaPairs m x

def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    {v : ℝ | ∃ x : Fin n → Plane, IsCentralConfiguration m x ∧ v = shapeEnergy m x}.Finite

-- @@ Proof
lemma sim_dist {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig y x) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ i j, ‖x i - x j‖ = s * ‖y i - y j‖ := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  refine ⟨|a|, abs_ne_zero.mpr ha, fun i j => ?_⟩
  have key : x i - x j = a • R (y i - y j) := by
    rw [hx i, hx j, map_sub, smul_sub]
    abel
  rw [key, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]

lemma invariance {n : ℕ} (m : Fin n → ℝ) {x y : Fin n → Plane}
    (h : SimilarConfig y x) : shapeEnergy m x = shapeEnergy m y := by
  obtain ⟨s, hs, hd⟩ := sim_dist h
  have hU : potential m x = potential m y / s := by
    unfold potential
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd i j]
    ring
  have hJ : inertiaPairs m x = s ^ 2 * inertiaPairs m y := by
    unfold inertiaPairs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd i j]
    ring
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  unfold shapeEnergy
  rw [hU, hJ]
  calc (potential m y / s) ^ 2 * (s ^ 2 * inertiaPairs m y)
      = potential m y ^ 2 * inertiaPairs m y * (s ^ 2 / s ^ 2) := by ring
    _ = potential m y ^ 2 * inertiaPairs m y := by rw [div_self hs2, mul_one]

theorem main : Hypothesis → Result := by
  intro hyp n m hm
  obtain ⟨S, hS, hcov⟩ := hyp n m hm
  refine (hS.image (shapeEnergy m)).subset ?_
  rintro v ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hsim⟩ := hcov x hx
  exact ⟨y, hy, (invariance m hsim).symm⟩
