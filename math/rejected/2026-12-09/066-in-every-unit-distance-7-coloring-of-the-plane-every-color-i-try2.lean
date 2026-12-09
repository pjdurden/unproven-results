-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- A 7-coloring of the plane in which no two points at distance 1 share a color. -/
def ProperUnit7 (c : Plane → Fin 7) : Prop :=
  ∀ x y : Plane, dist x y = 1 → c x ≠ c y

/-- In every proper unit-distance 7-coloring of the plane, every color `k` occurs at
some point whose unit circle sees all six other colors. -/
def Result : Prop :=
  ∀ c : Plane → Fin 7, ProperUnit7 c → ∀ k : Fin 7,
    ∃ x : Plane, c x = k ∧ ∀ j : Fin 7, j ≠ k → ∃ y : Plane, dist x y = 1 ∧ c y = j

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hH c hc k
  by_contra hne
  push_neg at hne
  classical
  have hfree : ∀ x : Plane, ∃ j : Fin 7, j ≠ k ∧
      (c x = k → ∀ y : Plane, dist x y = 1 → c y ≠ j) ∧ (c x ≠ k → j = c x) := by
    intro x
    by_cases hx : c x = k
    · obtain ⟨j, hjk, hj⟩ := hne x hx
      exact ⟨j, hjk, fun _ => hj, fun h => absurd hx h⟩
    · exact ⟨c x, hx, fun h => absurd h hx, fun _ => rfl⟩
  choose f hfk hf1 hf2 using hfree
  have hsucc : ∀ x : Plane, ∃ i : Fin 6, k.succAbove i = f x :=
    fun x => Fin.exists_succAbove_eq (hfk x)
  choose g hg using hsucc
  obtain ⟨x, y, hxy, hgxy⟩ := hH g
  have hfxy : f x = f y := by rw [← hg x, ← hg y, hgxy]
  have hyx : dist y x = 1 := by rw [dist_comm]; exact hxy
  by_cases hx : c x = k <;> by_cases hy : c y = k
  · exact hc x y hxy (hx.trans hy.symm)
  · apply hf1 x hx y hxy
    rw [← hf2 y hy]
    exact hfxy.symm
  · apply hf1 y hy x hyx
    rw [← hf2 x hx]
    exact hfxy
  · apply hc x y hxy
    rw [← hf2 x hx, ← hf2 y hy]
    exact hfxy

theorem reverse : Result → Hypothesis := by
  intro hR g
  by_contra h
  push_neg at h
  have hc : ProperUnit7 (fun x => (g x).castSucc) := by
    intro x y hxy heq
    exact h x y hxy (Fin.castSucc_injective _ heq)
  obtain ⟨x, hx, _⟩ := hR _ hc (Fin.last 6)
  exact (Fin.castSucc_lt_last (g x)).ne hx
