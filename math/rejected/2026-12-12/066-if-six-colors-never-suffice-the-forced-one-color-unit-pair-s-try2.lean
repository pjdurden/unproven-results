-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- There is a single radius `R` such that, for every six-coloring of the plane and
every center `z`, the closed disk of radius `R` about `z` contains two points at
distance exactly `1` with the same color. -/
def Result : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ (c : Plane → Fin 6) (z : Plane),
    ∃ x y : Plane, dist x z ≤ R ∧ dist y z ≤ R ∧ dist x y = 1 ∧ c x = c y

-- @@ Proof
lemma bounded_at_origin (h : Hypothesis) :
    ∃ N : ℕ, ∀ c : Plane → Fin 6, ∃ x y : Plane,
      ‖x‖ ≤ (N : ℝ) ∧ ‖y‖ ≤ (N : ℝ) ∧ dist x y = 1 ∧ c x = c y := by
  by_contra hne
  push_neg at hne
  choose C hC using hne
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hfin : ∀ x : Plane, ∃ k : Fin 6, ∀ᶠ n in (U : Filter ℕ), C n x = k := by
    intro x
    obtain ⟨k, hk⟩ := Ultrafilter.eq_pure_of_finite (U.map (fun n => C n x))
    refine ⟨k, ?_⟩
    have h1 : ({k} : Set (Fin 6)) ∈ U.map (fun n => C n x) := by
      rw [hk]
      exact Ultrafilter.mem_pure.2 (Set.mem_singleton k)
    rw [Ultrafilter.mem_map] at h1
    filter_upwards [h1] with n hn
    exact hn
  choose c hc using hfin
  obtain ⟨x, y, hxy, hcxy⟩ := h c
  have hU : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  obtain ⟨M, hM⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
  have hev : ∀ᶠ n in (U : Filter ℕ), M ≤ n :=
    (Filter.eventually_ge_atTop M).filter_mono hU
  obtain ⟨n, hn1, hn2, hn3⟩ := ((hc x).and ((hc y).and hev)).exists
  have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3
  have hxn : ‖x‖ ≤ (n : ℝ) := le_trans (le_max_left _ _) (le_trans hM hMn)
  have hyn : ‖y‖ ≤ (n : ℝ) := le_trans (le_max_right _ _) (le_trans hM hMn)
  exact hC n x y hxn hyn hxy (by rw [hn1, hn2, hcxy])

theorem main : Hypothesis → Result := by
  intro h
  obtain ⟨N, hN⟩ := bounded_at_origin h
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  intro c z
  obtain ⟨x, y, hx, hy, hxy, hcxy⟩ := hN (fun p => c (p + z))
  refine ⟨x + z, y + z, ?_, ?_, ?_, hcxy⟩
  · simp only [dist_eq_norm, add_sub_cancel_right]
    linarith
  · simp only [dist_eq_norm, add_sub_cancel_right]
    linarith
  · rw [dist_add_right]
    exact hxy

theorem reverse : Result → Hypothesis := by
  intro hR c
  obtain ⟨R, _, hres⟩ := hR
  obtain ⟨x, y, _, _, h1, h2⟩ := hres c 0
  exact ⟨x, y, h1, h2⟩
