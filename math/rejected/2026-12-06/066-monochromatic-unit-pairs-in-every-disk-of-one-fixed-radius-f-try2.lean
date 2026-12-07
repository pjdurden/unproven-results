-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- There is a single radius `R > 0` such that every six-coloring of the plane has,
inside every closed disk of radius `R`, two points at distance exactly `1` with the
same color. -/
def Result : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ (c : Plane → Fin 6) (p : Plane),
    ∃ x y : Plane, dist x p ≤ R ∧ dist y p ≤ R ∧ dist x y = 1 ∧ c x = c y

-- @@ Proof
theorem local_bad (hR : ¬ Result) (n : ℕ) :
    ∃ c : Plane → Fin 6, ∀ x y : Plane, ‖x‖ ≤ (n : ℝ) + 1 → ‖y‖ ≤ (n : ℝ) + 1 →
      dist x y = 1 → c x ≠ c y := by
  by_contra hn
  push_neg at hn
  apply hR
  unfold Result
  refine ⟨(n : ℝ) + 1, by positivity, fun c p => ?_⟩
  obtain ⟨x, y, hx, hy, hxy, hc⟩ := hn (fun z => c (z + p))
  refine ⟨x + p, y + p, ?_, ?_, ?_, hc⟩
  · rw [dist_eq_norm]; simpa using hx
  · rw [dist_eq_norm]; simpa using hy
  · rw [dist_add_right]; exact hxy

theorem main : Hypothesis → Result := by
  intro hH
  by_contra hR
  choose c hc using local_bad hR
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.atTop :=
    ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
  have hlim : ∀ z : Plane, ∃ i : Fin 6, ∀ᶠ n in (U : Filter ℕ), c n z = i := by
    intro z
    by_contra hz
    have hz' : ∀ i : Fin 6, ¬ ∀ᶠ n in (U : Filter ℕ), c n z = i :=
      fun i h => hz ⟨i, h⟩
    have h1 : ∀ i : Fin 6, ∀ᶠ n in (U : Filter ℕ), ¬ c n z = i :=
      fun i => Ultrafilter.eventually_not.mpr (hz' i)
    obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr h1).exists
    exact hn (c n z) rfl
  choose col hcol using hlim
  obtain ⟨x, y, hxy, hcxy⟩ := hH col
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max ‖x‖ ‖y‖ ≤ N := exists_nat_ge _
  have hev : ∀ᶠ n in (U : Filter ℕ), N ≤ n :=
    Filter.Eventually.filter_mono hU (Filter.eventually_ge_atTop N)
  obtain ⟨n, hnx, hny, hnN⟩ := ((hcol x).and ((hcol y).and hev)).exists
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hx : ‖x‖ ≤ (n : ℝ) + 1 := by
    have := le_max_left ‖x‖ ‖y‖
    linarith
  have hy : ‖y‖ ≤ (n : ℝ) + 1 := by
    have := le_max_right ‖x‖ ‖y‖
    linarith
  exact hc n x y hx hy hxy (by rw [hnx, hny, hcxy])

theorem reverse : Result → Hypothesis := by
  rintro ⟨R, _, h⟩ c
  obtain ⟨x, y, _, _, hxy, hcxy⟩ := h c 0
  exact ⟨x, y, hxy, hcxy⟩
