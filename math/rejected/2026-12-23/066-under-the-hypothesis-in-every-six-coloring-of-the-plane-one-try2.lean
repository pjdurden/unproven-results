-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- The set of distances realized by two points that both have color `i`. -/
def distSet (c : Plane → Fin 6) (i : Fin 6) : Set ℝ :=
  {r | ∃ x y : Plane, c x = i ∧ c y = i ∧ dist x y = r}

/-- In every six-coloring of the plane, some single color class realizes a set
of distances that is dense in some interval of positive reals. -/
def Result : Prop :=
  ∀ c : Plane → Fin 6, ∃ i : Fin 6, ∃ a b : ℝ,
    0 < a ∧ a < b ∧ Set.Ioo a b ⊆ closure (distSet c i)

-- @@ Proof
theorem cover_pos (h : Hypothesis) (c : Plane → Fin 6) (r : ℝ) (hr : 0 < r) :
    ∃ i, r ∈ distSet c i := by
  obtain ⟨x, y, hxy, hc⟩ := h (fun z => c (r • z))
  have hc' : c (r • x) = c (r • y) := hc
  refine ⟨c (r • x), r • x, r • y, rfl, hc'.symm, ?_⟩
  rw [dist_smul₀, hxy, Real.norm_eq_abs, abs_of_pos hr, mul_one]

def coverSets (c : Plane → Fin 6) : Option (Fin 6) → Set ℝ
  | none => Set.Iic 0
  | some i => closure (distSet c i)

theorem coverSets_closed (c : Plane → Fin 6) (o : Option (Fin 6)) :
    IsClosed (coverSets c o) := by
  cases o with
  | none => exact isClosed_Iic
  | some i => exact isClosed_closure

theorem coverSets_univ (h : Hypothesis) (c : Plane → Fin 6) :
    ⋃ o, coverSets c o = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  rw [Set.mem_iUnion]
  by_cases hr : r ≤ 0
  · exact ⟨none, hr⟩
  · obtain ⟨i, hi⟩ := cover_pos h c r (not_le.mp hr)
    exact ⟨some i, subset_closure hi⟩

theorem main : Hypothesis → Result := by
  intro h c
  have hd := dense_iUnion_interior_of_closed (coverSets_closed c) (coverSets_univ h c)
  obtain ⟨p, hp0, hp⟩ :=
    dense_iff_inter_open.mp hd (Set.Ioi (0:ℝ)) isOpen_Ioi ⟨1, Set.mem_Ioi.mpr one_pos⟩
  have hp0' : (0:ℝ) < p := hp0
  rw [Set.mem_iUnion] at hp
  obtain ⟨o, ho⟩ := hp
  cases o with
  | none =>
    exfalso
    have h1 : p ∈ coverSets c none := interior_subset ho
    have h2 : p ≤ 0 := h1
    linarith
  | some i =>
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p ho
    have hm : 0 < min ε p := lt_min hε hp0'
    have hm1 : min ε p ≤ ε := min_le_left _ _
    have hm2 : min ε p ≤ p := min_le_right _ _
    refine ⟨i, p - min ε p / 2, p + min ε p / 2, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      have hxb : x ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hxi : x ∈ coverSets c (some i) := interior_subset (hball hxb)
      exact hxi
