-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- Distinct points of `S` are at distance at least `2`. -/
def TwoSeparated (S : Set Plane) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 ≤ dist p q

/-- Remove open disks of radius `1/2` around three `2`-separated point sets.
Every 3-colouring of the plane has a monochromatic unit-distance pair whose
two points both lie outside all the removed disks. -/
def Result : Prop :=
  ∀ S : Fin 3 → Set Plane, (∀ i, TwoSeparated (S i)) →
    ∀ c : Plane → Fin 3, ∃ x y : Plane, dist x y = 1 ∧ c x = c y ∧
      (∀ i, ∀ p ∈ S i, (1:ℝ)/2 ≤ dist x p) ∧
      (∀ i, ∀ p ∈ S i, (1:ℝ)/2 ≤ dist y p)

-- @@ Proof
open Classical in
/-- Colours `0,1,2` mark the holes, colours `3,4,5` carry the given colouring. -/
def recolor (S : Fin 3 → Set Plane) (c : Plane → Fin 3) (x : Plane) : Fin 6 :=
  if h : ∃ i, ∃ p ∈ S i, dist x p < (1:ℝ)/2 then
    ⟨(Classical.choose h).val, lt_trans (Classical.choose h).isLt (by norm_num)⟩
  else ⟨(c x).val + 3, by have := (c x).isLt; omega⟩

lemma recolor_pos (S : Fin 3 → Set Plane) (c : Plane → Fin 3) (x : Plane)
    (hx : ∃ i, ∃ p ∈ S i, dist x p < (1:ℝ)/2) :
    (recolor S c x).val = (Classical.choose hx).val := by
  unfold recolor
  rw [dif_pos hx]

lemma recolor_neg (S : Fin 3 → Set Plane) (c : Plane → Fin 3) (x : Plane)
    (hx : ¬ ∃ i, ∃ p ∈ S i, dist x p < (1:ℝ)/2) :
    (recolor S c x).val = (c x).val + 3 := by
  unfold recolor
  rw [dif_neg hx]

theorem main : Hypothesis → Result := by
  intro hH S hS c
  obtain ⟨x, y, hxy, hc⟩ := hH (recolor S c)
  have hv := congrArg Fin.val hc
  by_cases hx : ∃ i, ∃ p ∈ S i, dist x p < (1:ℝ)/2
  · by_cases hy : ∃ i, ∃ p ∈ S i, dist y p < (1:ℝ)/2
    · exfalso
      rw [recolor_pos S c x hx, recolor_pos S c y hy] at hv
      have hij : Classical.choose hx = Classical.choose hy := Fin.ext hv
      obtain ⟨p, hp, hxp⟩ := Classical.choose_spec hx
      obtain ⟨q, hq, hyq⟩ := Classical.choose_spec hy
      rw [← hij] at hq
      by_cases hpq : p = q
      · rw [hpq] at hxp
        have := dist_triangle_right x y q
        linarith
      · have h2 := hS (Classical.choose hx) p hp q hq hpq
        have t1 := dist_triangle p x q
        have t2 := dist_triangle x y q
        rw [dist_comm p x] at t1
        linarith
    · exfalso
      rw [recolor_pos S c x hx, recolor_neg S c y hy] at hv
      have := (Classical.choose hx).isLt
      omega
  · by_cases hy : ∃ i, ∃ p ∈ S i, dist y p < (1:ℝ)/2
    · exfalso
      rw [recolor_neg S c x hx, recolor_pos S c y hy] at hv
      have := (Classical.choose hy).isLt
      omega
    · refine ⟨x, y, hxy, ?_, ?_, ?_⟩
      · rw [recolor_neg S c x hx, recolor_neg S c y hy] at hv
        exact Fin.ext (by omega)
      · intro i p hp
        by_contra h
        exact hx ⟨i, p, hp, not_le.mp h⟩
      · intro i p hp
        by_contra h
        exact hy ⟨i, p, hp, not_le.mp h⟩
