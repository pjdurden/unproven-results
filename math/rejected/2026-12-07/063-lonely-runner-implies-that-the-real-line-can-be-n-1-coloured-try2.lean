-- @@ Hyp
/-- Position on the circle of circumference one, at time `t`, of a runner with constant
speed `s` that starts at the origin at time zero. -/
def runnerPos (s t : ℝ) : UnitAddCircle := ((t * s : ℝ) : UnitAddCircle)

/-- Lonely runner conjecture: for any number `k` of runners with pairwise distinct constant
real speeds, starting together on the unit circle, each runner is at some time at (arc)
distance at least `1 / k` from all the others. -/
def Hypothesis : Prop :=
  ∀ (k : ℕ) (v : Fin k → ℝ), Function.Injective v →
    ∀ i : Fin k, ∃ t : ℝ, 0 ≤ t ∧
      ∀ j : Fin k, j ≠ i →
        (1 : ℝ) / (k : ℝ) ≤ dist (runnerPos (v i) t) (runnerPos (v j) t)

-- @@ Stmt
/-- Any `n` distinct nonzero forbidden distances on the real line can be avoided by an
`(n+1)`-colouring: no two points at one of the given distances get the same colour. -/
def Result : Prop :=
  ∀ (n : ℕ) (D : Fin n → ℝ), Function.Injective D → (∀ i, D i ≠ 0) →
    ∃ c : ℝ → ℕ, (∀ x, c x < n + 1) ∧ ∀ x : ℝ, ∀ i : Fin n, c (x + D i) ≠ c x

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro h
  unfold Hypothesis at h
  unfold Result
  intro n D hD hne
  have hinj : Function.Injective (Fin.cons (0:ℝ) D : Fin (n+1) → ℝ) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, hD⟩
    rintro ⟨i, hi⟩
    exact hne i hi
  obtain ⟨t, -, ht⟩ := h (n+1) (Fin.cons (0:ℝ) D : Fin (n+1) → ℝ) hinj 0
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have z : ((0:ℝ) : UnitAddCircle) = 0 := by first | rfl | simp
  have key : ∀ i : Fin n, (1:ℝ) / ((n:ℝ) + 1) ≤ ‖((t * D i : ℝ) : UnitAddCircle)‖ := by
    intro i
    have h1 := ht i.succ (Fin.succ_ne_zero i)
    simp only [runnerPos, Fin.cons_zero, Fin.cons_succ, mul_zero] at h1
    rw [dist_eq_norm, z, zero_sub, norm_neg, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  refine ⟨fun x => ⌊((n:ℝ) + 1) * Int.fract (t * x)⌋₊, ?_, ?_⟩
  · intro x
    show ⌊((n:ℝ) + 1) * Int.fract (t * x)⌋₊ < n + 1
    have h0 : 0 ≤ ((n:ℝ) + 1) * Int.fract (t * x) := mul_nonneg hn.le (Int.fract_nonneg _)
    rw [Nat.floor_lt h0]
    have hf := Int.fract_lt_one (t * x)
    have := mul_lt_mul_of_pos_left hf hn
    rw [mul_one] at this
    push_cast
    linarith
  · intro x i hc
    dsimp only at hc
    have hA0 : 0 ≤ ((n:ℝ) + 1) * Int.fract (t * x) := mul_nonneg hn.le (Int.fract_nonneg _)
    have hB0 : 0 ≤ ((n:ℝ) + 1) * Int.fract (t * (x + D i)) :=
      mul_nonneg hn.le (Int.fract_nonneg _)
    have hA1 := Nat.floor_le hA0
    have hA2 := Nat.lt_floor_add_one (((n:ℝ) + 1) * Int.fract (t * x))
    have hB1 := Nat.floor_le hB0
    have hB2 := Nat.lt_floor_add_one (((n:ℝ) + 1) * Int.fract (t * (x + D i)))
    rw [hc] at hB1 hB2
    have hnorm : ‖((t * D i : ℝ) : UnitAddCircle)‖
        ≤ |Int.fract (t * (x + D i)) - Int.fract (t * x)| := by
      have e := AddCircle.norm_eq (p := (1:ℝ)) (x := t * D i)
      simp only [inv_one, one_mul, mul_one] at e
      have e' : Int.fract (t * (x + D i)) - Int.fract (t * x)
          = t * D i - (((⌊t * (x + D i)⌋ - ⌊t * x⌋ : ℤ)) : ℝ) := by
        simp only [Int.fract]
        push_cast
        ring
      rw [e', e]
      exact round_le _ _
    have hlt : |Int.fract (t * (x + D i)) - Int.fract (t * x)| * ((n:ℝ) + 1) < 1 := by
      have e : |Int.fract (t * (x + D i)) - Int.fract (t * x)| * ((n:ℝ) + 1)
          = |((n:ℝ) + 1) * Int.fract (t * (x + D i)) - ((n:ℝ) + 1) * Int.fract (t * x)| := by
        rw [← mul_sub, abs_mul, abs_of_pos hn]
        ring
      rw [e, abs_sub_lt_iff]
      constructor <;> linarith
    have hge : 1 ≤ |Int.fract (t * (x + D i)) - Int.fract (t * x)| * ((n:ℝ) + 1) := by
      have := (key i).trans hnorm
      rwa [div_le_iff₀ hn] at this
    linarith
