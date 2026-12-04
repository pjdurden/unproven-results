-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- Euclidean 3-space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- In any coloring of 3-space (with any set of colors) having no two points at
distance 1 with the same color, every plane `{p + a u + b v}` (`u, v` orthonormal)
carries more than six distinct colors. -/
def Result : Prop :=
  ∀ (ι : Type) (c : Space3 → ι), (∀ x y : Space3, dist x y = 1 → c x ≠ c y) →
    ∀ p u v : Space3, ‖u‖ = 1 → ‖v‖ = 1 → @inner ℝ Space3 _ u v = 0 →
      6 < (Set.range fun ab : ℝ × ℝ => c (p + ab.1 • u + ab.2 • v)).encard

-- @@ Proof
def emb (p u v : Space3) (w : Plane) : Space3 := p + w 0 • u + w 1 • v

lemma norm_comb (u v : Space3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : @inner ℝ Space3 _ u v = 0)
    (a b : ℝ) : ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
    huv, hu, hv, Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]

lemma emb_dist (p u v : Space3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : @inner ℝ Space3 _ u v = 0)
    (x y : Plane) : dist (emb p u v x) (emb p u v y) = dist x y := by
  have hw : emb p u v x - emb p u v y = (x 0 - y 0) • u + (x 1 - y 1) • v := by
    simp only [emb, sub_smul]
    abel
  rw [dist_eq_norm (emb p u v x) (emb p u v y), hw, EuclideanSpace.dist_eq x y,
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← norm_comb u v hu hv huv (x 0 - y 0) (x 1 - y 1), Real.sqrt_sq (norm_nonneg _)]

lemma injOn_fin6 {ι : Type} (S : Set ι) (hlt : S.encard ≤ 6) :
    ∃ f : ι → Fin 6, ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j := by
  classical
  have hfin : S.Finite := by
    first
    | exact Set.finite_of_encard_le_coe hlt
    | exact Set.encard_lt_top_iff.mp (lt_of_le_of_lt hlt (by simp))
    | exact Set.encard_lt_top_iff.mp (lt_of_le_of_lt hlt (by decide))
    | exact Set.encard_lt_top_iff.mp (lt_of_le_of_lt hlt (ENat.coe_lt_top 6))
  letI : Fintype S := hfin.fintype
  have h1 : S.encard = (Fintype.card S : ℕ∞) := by
    first
    | rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
    | rw [← Set.toFinset_card, ← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    | simp [Set.encard_eq_coe_toFinset_card]
    | simp [Set.encard, ENat.card_eq_coe_fintype_card]
  rw [h1] at hlt
  have h6 : Fintype.card S ≤ 6 := by
    first
    | exact_mod_cast hlt
    | exact ENat.coe_le_coe.mp hlt
    | simpa using hlt
  refine ⟨fun i => if hi : i ∈ S then Fin.castLE h6 (Fintype.equivFin S ⟨i, hi⟩) else 0, ?_⟩
  intro i hi j hj hij
  simp only [dif_pos hi, dif_pos hj] at hij
  have h2 : Fintype.equivFin S ⟨i, hi⟩ = Fintype.equivFin S ⟨j, hj⟩ := by
    first
    | exact Fin.castLE_injective h6 hij
    | exact Fin.ext (by simpa using congrArg Fin.val hij)
  exact congrArg Subtype.val ((Fintype.equivFin S).injective h2)

theorem main : Hypothesis → Result := by
  intro h ι c hc p u v hu hv huv
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨f, hf⟩ := injOn_fin6 _ hlt
  obtain ⟨x, y, hxy, hfxy⟩ := h (fun w => f (c (emb p u v w)))
  have hmem : ∀ w : Plane,
      c (emb p u v w) ∈ Set.range fun ab : ℝ × ℝ => c (p + ab.1 • u + ab.2 • v) :=
    fun w => ⟨(w 0, w 1), rfl⟩
  have hcol : c (emb p u v x) = c (emb p u v y) := hf _ (hmem x) _ (hmem y) hfxy
  exact hc _ _ ((emb_dist p u v hu hv huv x y).trans hxy) hcol
