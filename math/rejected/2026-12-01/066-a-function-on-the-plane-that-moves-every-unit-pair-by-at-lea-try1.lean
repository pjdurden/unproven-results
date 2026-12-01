-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- Any real function on the plane that changes by at least 1 across every pair of
points at distance 1 has range not contained in any closed interval of length 5. -/
def Result : Prop :=
  ∀ f : Plane → ℝ, (∀ x y : Plane, dist x y = 1 → 1 ≤ |f x - f y|) →
    ∀ a : ℝ, ∃ p : Plane, f p < a ∨ a + 5 < f p

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro H
  have H' : ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y := H
  unfold Result
  intro f hf a
  by_contra hcon
  push_neg at hcon
  have h0 : ∀ p, 0 ≤ f p - a := fun p => by linarith [(hcon p).1]
  have h6 : ∀ p, ⌊f p - a⌋₊ < 6 := fun p =>
    (Nat.floor_lt (h0 p)).2 (by push_cast; linarith [(hcon p).2])
  obtain ⟨x, y, hxy, hc⟩ := H' (fun p => ⟨⌊f p - a⌋₊, h6 p⟩)
  have he : ⌊f x - a⌋₊ = ⌊f y - a⌋₊ := congrArg Fin.val hc
  have hx := (Nat.floor_eq_iff (h0 x)).1 rfl
  have hy := (Nat.floor_eq_iff (h0 y)).1 he.symm
  have h1 := hf x y hxy
  have hlt : |f x - f y| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  linarith

theorem reverse : Result → Hypothesis := by
  intro R
  have R' : ∀ f : Plane → ℝ, (∀ x y : Plane, dist x y = 1 → 1 ≤ |f x - f y|) →
      ∀ a : ℝ, ∃ p : Plane, f p < a ∨ a + 5 < f p := R
  show ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y
  intro c
  by_contra hne
  push_neg at hne
  have hf : ∀ x y : Plane, dist x y = 1 →
      1 ≤ |((c x : ℕ) : ℝ) - ((c y : ℕ) : ℝ)| := by
    intro x y hxy
    by_contra hlt
    push_neg at hlt
    rw [abs_lt] at hlt
    have hv : (c x : ℕ) ≠ (c y : ℕ) := fun h => hne x y hxy (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · have h2 : (c x : ℕ) + 1 ≤ (c y : ℕ) := h
      have h' : ((c x : ℕ) : ℝ) + 1 ≤ ((c y : ℕ) : ℝ) := by exact_mod_cast h2
      linarith [hlt.1, hlt.2]
    · have h2 : (c y : ℕ) + 1 ≤ (c x : ℕ) := h
      have h' : ((c y : ℕ) : ℝ) + 1 ≤ ((c x : ℕ) : ℝ) := by exact_mod_cast h2
      linarith [hlt.1, hlt.2]
  obtain ⟨p, hp⟩ := R' (fun p => ((c p : ℕ) : ℝ)) hf 0
  have hp' : ((c p : ℕ) : ℝ) < 0 ∨ 0 + 5 < ((c p : ℕ) : ℝ) := hp
  have h5 : ((c p : ℕ) : ℝ) ≤ 5 := by
    have hl := (c p).isLt
    have : (c p : ℕ) ≤ 5 := by omega
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ ((c p : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases hp' with hp' | hp' <;> linarith
