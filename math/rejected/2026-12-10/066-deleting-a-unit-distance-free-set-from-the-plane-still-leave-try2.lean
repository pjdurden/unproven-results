-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- For every distance `r > 0`, every set `A` of points of the plane containing no two
points at distance `r`, and every 5-coloring of the plane, there are two points outside
`A`, at distance `r`, with the same color. That is, removing any independent set from
the distance-`r` graph of the plane leaves a graph of chromatic number at least 6. -/
def Result : Prop :=
  ∀ r : ℝ, 0 < r → ∀ A : Set Plane, (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ r) →
    ∀ c : Plane → Fin 5, ∃ x y : Plane, x ∉ A ∧ y ∉ A ∧ dist x y = r ∧ c x = c y

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h r hr A hA c
  classical
  obtain ⟨x, y, hxy, hc⟩ :=
    h (fun p => if r • p ∈ A then Fin.last 5 else (c (r • p)).castSucc)
  have hd : dist (r • x) (r • y) = r := by
    rw [dist_smul₀, hxy, Real.norm_of_nonneg hr.le, mul_one]
  by_cases hx : r • x ∈ A <;> by_cases hy : r • y ∈ A
  · exact absurd hd (hA _ hx _ hy)
  · simp only [if_pos hx, if_neg hy] at hc
    exact absurd hc.symm (ne_of_lt (Fin.castSucc_lt_last _))
  · simp only [if_neg hx, if_pos hy] at hc
    exact absurd hc (ne_of_lt (Fin.castSucc_lt_last _))
  · simp only [if_neg hx, if_neg hy] at hc
    exact ⟨_, _, hx, hy, hd, Fin.castSucc_inj.mp hc⟩

theorem reverse : Result → Hypothesis := by
  intro hR c
  by_contra hne
  push_neg at hne
  have hA : ∀ x ∈ {p : Plane | c p = Fin.last 5},
      ∀ y ∈ {p : Plane | c p = Fin.last 5}, dist x y ≠ 1 := by
    intro x hx y hy hd
    exact hne x y hd
      ((show c x = Fin.last 5 from hx).trans (show c y = Fin.last 5 from hy).symm)
  obtain ⟨x, y, hx, hy, hd, hc⟩ := hR 1 one_pos _ hA
    (fun p => if h : c p = Fin.last 5 then (0 : Fin 5) else (c p).castPred h)
  have hx' : c x ≠ Fin.last 5 := hx
  have hy' : c y ≠ Fin.last 5 := hy
  simp only [dif_neg hx', dif_neg hy'] at hc
  have hxy : c x = c y := by
    simpa [Fin.castSucc_castPred] using congrArg Fin.castSucc hc
  exact hne x y hd hxy
