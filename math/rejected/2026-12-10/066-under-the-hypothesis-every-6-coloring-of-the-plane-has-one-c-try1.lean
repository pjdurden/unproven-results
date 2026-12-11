-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- In every 6-coloring of the plane, some single color class contains pairs of
points at infinitely many distinct positive integer distances. -/
def Result : Prop :=
  ∀ c : Plane → Fin 6, ∃ i : Fin 6,
    Set.Infinite {n : ℕ | 0 < n ∧ ∃ x y : Plane, dist x y = (n : ℝ) ∧ c x = i ∧ c y = i}

-- @@ Proof
theorem scaled_pair (h : Hypothesis) (c : Plane → Fin 6) (n : ℕ) :
    ∃ i : Fin 6, ∃ x y : Plane, dist x y = ((n + 1 : ℕ) : ℝ) ∧ c x = i ∧ c y = i := by
  obtain ⟨x, y, hxy, hc⟩ := h (fun z => c (((n + 1 : ℕ) : ℝ) • z))
  refine ⟨c (((n + 1 : ℕ) : ℝ) • x), ((n + 1 : ℕ) : ℝ) • x, ((n + 1 : ℕ) : ℝ) • y,
    ?_, rfl, hc.symm⟩
  have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  rw [dist_smul₀, hxy, mul_one, Real.norm_eq_abs, abs_of_nonneg hpos]

theorem main : Hypothesis → Result := by
  intro h c
  choose f hf using scaled_pair h c
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber f
  refine ⟨i, ?_⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ↥(f ⁻¹' {i}) => k.1 + 1) ?_ ?_
  · intro a b hab
    apply Subtype.ext
    have : a.1 + 1 = b.1 + 1 := hab
    omega
  · intro k
    have hk : f k.1 = i := k.2
    obtain ⟨x, y, hd, hx, hy⟩ := hf k.1
    simp only [Set.mem_setOf_eq]
    exact ⟨Nat.succ_pos _, x, y, hd, hx.trans hk, hy.trans hk⟩
