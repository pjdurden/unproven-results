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
/-- Local rigidity: near any collision-free planar configuration, every central
configuration has mutual distances proportional to those of that configuration. -/
def Result : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ x : Fin n → Plane, Function.Injective x →
      ∃ U ∈ nhds x, ∀ y ∈ U, IsCentralConfiguration m y →
        ∃ t : ℝ, 0 < t ∧ ∀ i j, ‖y i - y j‖ = t * ‖x i - x j‖

-- @@ Proof
/-- Sum of all mutual distances. -/
def pairDist {n : ℕ} (x : Fin n → Plane) : ℝ := ∑ i, ∑ j, ‖x i - x j‖

/-- Normalized distance matrix, a similarity invariant. -/
def shape {n : ℕ} (x : Fin n → Plane) : Fin n → Fin n → ℝ :=
  fun i j => ‖x i - x j‖ / pairDist x

lemma pairDist_pos {n : ℕ} {x : Fin n → Plane} (hx : Function.Injective x)
    (i j : Fin n) (hij : i ≠ j) : 0 < pairDist x := by
  have h0 : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij))
  show 0 < ∑ i', ∑ j', ‖x i' - x j'‖
  calc 0 < ‖x i - x j‖ := h0
    _ ≤ ∑ j', ‖x i - x j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖x i - x j'‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖x i' - x j'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖x i' - x j'‖)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)

lemma shape_similar {n : ℕ} {y x : Fin n → Plane} (h : SimilarConfig y x) :
    shape x = shape y := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  have hd : ∀ i j, ‖x i - x j‖ = |a| * ‖y i - y j‖ := by
    intro i j
    have hR : R (y i) - R (y j) = R (y i - y j) := (map_sub R _ _).symm
    rw [hx i, hx j, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, hR,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  have hD : pairDist x = |a| * pairDist y := by
    unfold pairDist
    simp_rw [hd, Finset.mul_sum]
  funext i j
  simp only [shape]
  rw [hd, hD, mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

lemma pairDist_continuous {n : ℕ} : Continuous (fun z : Fin n → Plane => pairDist z) := by
  show Continuous fun z : Fin n → Plane => ∑ i, ∑ j, ‖z i - z j‖
  first
    | fun_prop
    | exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        ((continuous_apply i).sub (continuous_apply j)).norm
    | exact Continuous.finset_sum _ fun i _ => Continuous.finset_sum _ fun j _ =>
        ((continuous_apply i).sub (continuous_apply j)).norm
    | continuity

theorem main : Hypothesis → Result := by
  intro hH n m hm x hx
  obtain ⟨S, hSfin, hS⟩ := hH n m hm
  by_cases hn : ∃ i j : Fin n, i ≠ j
  · obtain ⟨i0, j0, hij⟩ := hn
    have hDx : 0 < pairDist x := pairDist_pos hx i0 j0 hij
    have hDc : Continuous (fun z : Fin n → Plane => pairDist z) := pairDist_continuous
    have hcont : ContinuousAt shape x := by
      rw [continuousAt_pi]
      intro i
      rw [continuousAt_pi]
      intro j
      show ContinuousAt (fun y : Fin n → Plane => ‖y i - y j‖ / pairDist y) x
      exact (((continuous_apply i).sub (continuous_apply j)).norm.continuousAt).div
        hDc.continuousAt hDx.ne'
    have hsub : shape '' S \ {shape x} ⊆ shape '' S :=
      fun z (hz : z ∈ shape '' S \ {shape x}) => hz.1
    have hclosed : IsClosed (shape '' S \ {shape x}) :=
      ((hSfin.image shape).subset hsub).isClosed
    have hmem : shape x ∈ (shape '' S \ {shape x})ᶜ := by simp
    have hU : shape ⁻¹' (shape '' S \ {shape x})ᶜ ∈ nhds x :=
      hcont.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hmem)
    refine ⟨_, hU, fun y hyU hy => ?_⟩
    obtain ⟨z, hzS, hzy⟩ := hS y hy
    have hfy : shape y = shape x := by
      by_contra hne
      have himg : shape y ∈ shape '' S := ⟨z, hzS, (shape_similar hzy).symm⟩
      have hns : shape y ∉ ({shape x} : Set (Fin n → Fin n → ℝ)) := by
        rw [Set.mem_singleton_iff]; exact hne
      exact hyU (Set.mem_diff_of_mem himg hns)
    have hDy : 0 < pairDist y := pairDist_pos hy.1 i0 j0 hij
    refine ⟨pairDist y / pairDist x, div_pos hDy hDx, fun i j => ?_⟩
    have h1 := congrFun (congrFun hfy i) j
    simp only [shape] at h1
    rw [div_eq_div_iff hDy.ne' hDx.ne'] at h1
    rw [div_mul_eq_mul_div, eq_div_iff hDx.ne']
    linear_combination h1
  · simp only [not_exists, not_not] at hn
    refine ⟨Set.univ, Filter.univ_mem, fun y _ _ => ⟨1, one_pos, fun i j => ?_⟩⟩
    rw [hn i j]
    simp
