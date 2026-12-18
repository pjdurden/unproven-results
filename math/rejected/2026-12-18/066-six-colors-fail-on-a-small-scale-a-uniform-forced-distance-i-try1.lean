-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- Colorings with no monochromatic unit-distance pair inside the ball of radius `n`. -/
def avoidSet (n : ℕ) : Set (Plane → Fin 6) :=
  ⋂ x : Plane, ⋂ y : Plane, ⋂ (_ : ‖x‖ ≤ n ∧ ‖y‖ ≤ n ∧ dist x y = 1),
    {c : Plane → Fin 6 | c x ≠ c y}

/-- There is a fixed scale `ε > 0` such that every 6-coloring of the closed unit disk
has two points at distance exactly `ε` with the same color. -/
def Result : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ c : Plane → Fin 6, ∃ x y : Plane,
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ dist x y = ε ∧ c x = c y

-- @@ Proof
lemma mem_avoidSet {n : ℕ} {c : Plane → Fin 6} :
    c ∈ avoidSet n ↔
      ∀ x y : Plane, ‖x‖ ≤ n ∧ ‖y‖ ≤ n ∧ dist x y = 1 → c x ≠ c y := by
  unfold avoidSet
  simp only [Set.mem_iInter, Set.mem_setOf_eq]

lemma bounded_witness (h : Hypothesis) :
    ∃ n : ℕ, ∀ c : Plane → Fin 6, ∃ x y : Plane,
      ‖x‖ ≤ n ∧ ‖y‖ ≤ n ∧ dist x y = 1 ∧ c x = c y := by
  letI : TopologicalSpace (Fin 6) := ⊥
  haveI : DiscreteTopology (Fin 6) := ⟨rfl⟩
  by_contra hne
  have key : ∀ n : ℕ, (avoidSet n).Nonempty := by
    intro n
    by_contra hn
    apply hne
    refine ⟨n, fun c => ?_⟩
    by_contra hc
    apply hn
    refine ⟨c, mem_avoidSet.2 ?_⟩
    rintro x y ⟨hx, hy, hd⟩ hxy
    exact hc ⟨x, y, hx, hy, hd, hxy⟩
  have hclosed : ∀ n : ℕ, IsClosed (avoidSet n) := by
    intro n
    unfold avoidSet
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    have hcont : Continuous fun c : Plane → Fin 6 => (c x, c y) := by
      first
        | fun_prop
        | exact (continuous_apply x).prodMk (continuous_apply y)
        | exact (continuous_apply x).prod_mk (continuous_apply y)
    exact (isClosed_discrete {p : Fin 6 × Fin 6 | p.1 ≠ p.2}).preimage hcont
  have hmono : ∀ n : ℕ, avoidSet (n + 1) ⊆ avoidSet n := by
    intro n c hc
    rw [mem_avoidSet] at hc ⊢
    rintro x y ⟨hx, hy, hd⟩
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact hc x y ⟨hx.trans hn, hy.trans hn, hd⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    avoidSet hmono key (hclosed 0).isCompact hclosed
  obtain ⟨x, y, hd, hxy⟩ := h c
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
  have hcn := mem_avoidSet.1 (Set.mem_iInter.1 hc n)
  exact hcn x y ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn, hd⟩ hxy

theorem main : Hypothesis → Result := by
  intro h
  obtain ⟨n, hn⟩ := bounded_witness h
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hsn : 1 / ((n : ℝ) + 1) * ((n : ℝ) + 1) = 1 := by
    first
      | exact one_div_mul_cancel hpos.ne'
      | field_simp
  refine ⟨1 / ((n : ℝ) + 1), hs0, fun c => ?_⟩
  obtain ⟨x, y, hx, hy, hd, hxy⟩ := hn (fun z => c ((1 / ((n : ℝ) + 1)) • z))
  have hball : ∀ z : Plane, ‖z‖ ≤ (n : ℝ) → ‖(1 / ((n : ℝ) + 1)) • z‖ ≤ 1 := by
    intro z hz
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    calc 1 / ((n : ℝ) + 1) * ‖z‖ ≤ 1 / ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ = 1 := hsn
  refine ⟨(1 / ((n : ℝ) + 1)) • x, (1 / ((n : ℝ) + 1)) • y, hball x hx, hball y hy, ?_, hxy⟩
  rw [dist_smul₀, hd, mul_one, Real.norm_of_nonneg hs0.le]

theorem reverse : Result → Hypothesis := by
  rintro ⟨ε, hε, hR⟩ c
  obtain ⟨x, y, -, -, hd, hxy⟩ := hR (fun z => c (ε⁻¹ • z))
  refine ⟨ε⁻¹ • x, ε⁻¹ • y, ?_, hxy⟩
  rw [dist_smul₀, hd, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_cancel₀ hε.ne']
