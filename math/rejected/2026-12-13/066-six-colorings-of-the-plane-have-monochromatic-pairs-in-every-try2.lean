-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- There is a radius `R` such that, at every scale `r > 0`, every `6`-coloring of the
plane has, inside every closed disk of radius `R * r`, two points at distance exactly `r`
with the same color. -/
def Result : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ (r : ℝ), 0 < r → ∀ (c : Plane → Fin 6) (z : Plane),
    ∃ x y : Plane, dist x z ≤ R * r ∧ dist y z ≤ R * r ∧ dist x y = r ∧ c x = c y

-- @@ Proof
theorem isOpen_eq_at (a b : Plane) : IsOpen {c : Plane → Fin 6 | c a = c b} := by
  have h : {c : Plane → Fin 6 | c a = c b} =
      ⋃ i : Fin 6, ((fun c : Plane → Fin 6 => c a) ⁻¹' {i} ∩
        (fun c : Plane → Fin 6 => c b) ⁻¹' {i}) := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨c b, h, rfl⟩
    · rintro ⟨i, h1, h2⟩
      rw [h1, h2]
  rw [h]
  exact isOpen_iUnion fun i =>
    ((isOpen_discrete _).preimage (continuous_apply a)).inter
      ((isOpen_discrete _).preimage (continuous_apply b))

theorem finite_config (h : Hypothesis) :
    ∃ t : Finset {p : Plane × Plane // dist p.1 p.2 = 1},
      ∀ c : Plane → Fin 6, ∃ p ∈ t, c p.1.1 = c p.1.2 := by
  have hcpt : IsCompact (Set.univ : Set (Plane → Fin 6)) := isCompact_univ
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover
    (fun p : {p : Plane × Plane // dist p.1 p.2 = 1} =>
      {c : Plane → Fin 6 | c p.1.1 = c p.1.2})
    (fun p => isOpen_eq_at _ _)
    (by
      intro c _
      obtain ⟨x, y, hxy, hc⟩ := h c
      exact Set.mem_iUnion.2 ⟨⟨(x, y), hxy⟩, hc⟩)
  refine ⟨t, fun c => ?_⟩
  have := ht (Set.mem_univ c)
  simp only [Set.mem_iUnion, Set.mem_setOf_eq] at this
  obtain ⟨p, hp, hc⟩ := this
  exact ⟨p, hp, hc⟩

theorem main : Hypothesis → Result := by
  intro h
  obtain ⟨t, ht⟩ := finite_config h
  refine ⟨∑ q ∈ t, (‖q.1.1‖ + ‖q.1.2‖) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun q _ => by positivity) one_pos, ?_⟩
  intro r hr c z
  obtain ⟨p, hp, hc⟩ := ht (fun w => c (z + r • w))
  have hS : ‖p.1.1‖ + ‖p.1.2‖ ≤ ∑ q ∈ t, (‖q.1.1‖ + ‖q.1.2‖) :=
    Finset.single_le_sum
      (f := fun q : {p : Plane × Plane // dist p.1 p.2 = 1} => ‖q.1.1‖ + ‖q.1.2‖)
      (fun q _ => by positivity) hp
  have h1 := norm_nonneg p.1.1
  have h2 := norm_nonneg p.1.2
  have key : ∀ a : Plane, ‖a‖ ≤ ∑ q ∈ t, (‖q.1.1‖ + ‖q.1.2‖) + 1 →
      dist (z + r • a) z ≤ (∑ q ∈ t, (‖q.1.1‖ + ‖q.1.2‖) + 1) * r := by
    intro a ha
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [mul_le_mul_of_nonneg_left ha hr.le]
  refine ⟨z + r • p.1.1, z + r • p.1.2, key _ (by linarith), key _ (by linarith), ?_, hc⟩
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr, p.2, mul_one]

theorem reverse : Result → Hypothesis := by
  rintro ⟨R, _, hR⟩ c
  obtain ⟨x, y, _, _, hxy, hc⟩ := hR 1 one_pos c 0
  exact ⟨x, y, hxy, hc⟩
