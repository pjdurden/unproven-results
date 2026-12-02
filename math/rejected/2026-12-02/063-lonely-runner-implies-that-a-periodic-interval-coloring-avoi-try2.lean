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
/-- For every finite set `D` of positive reals there is a length `L > 0` such that coloring
the interval `[jL, (j+1)L)` with color `j mod (|D|+1)` gives any two points at a distance
in `D` different colors. -/
def Result : Prop :=
  ∀ (D : Finset ℝ), (∀ d ∈ D, 0 < d) →
    ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ, |x - y| ∈ D →
      ⌊x / L⌋ % ((D.card : ℤ) + 1) ≠ ⌊y / L⌋ % ((D.card : ℤ) + 1)

-- @@ Proof
lemma norm_le_abs_sub_int (r : ℝ) (m : ℤ) :
    ‖((r : ℝ) : UnitAddCircle)‖ ≤ |r - m| := by
  have h : ‖((r : ℝ) : UnitAddCircle)‖ = |r - round r| := by
    first
      | exact UnitAddCircle.norm_eq
      | simp [AddCircle.norm_eq]
  rw [h]
  exact round_le r m

theorem main : Hypothesis → Result := by
  intro H
  unfold Hypothesis at H
  unfold Result
  intro D hD
  set n := D.card with hn
  have hK : (0:ℝ) < (n:ℝ) + 1 := by positivity
  let w : Fin n → ℝ := fun j => ((D.equivFin.symm j : D) : ℝ)
  let v : Fin (n+1) → ℝ := Fin.cons (0:ℝ) w
  have hw : Function.Injective w := by
    intro a b hab
    exact D.equivFin.symm.injective (Subtype.ext hab)
  have hv : Function.Injective v := by
    refine Fin.cons_injective_iff.mpr ⟨?_, hw⟩
    rintro ⟨j, hj⟩
    have h0 := hD _ (D.equivFin.symm j).2
    have hj' : ((D.equivFin.symm j : D) : ℝ) = 0 := hj
    linarith
  obtain ⟨t, ht0, ht⟩ := H (n+1) v hv 0
  have key : ∀ d ∈ D, 1 / ((n:ℝ) + 1) ≤ ‖((t * d : ℝ) : UnitAddCircle)‖ := by
    intro d hd
    have h1 := ht (Fin.succ (D.equivFin ⟨d, hd⟩)) (Fin.succ_ne_zero _)
    have e0 : runnerPos (v 0) t = 0 := by
      simp only [runnerPos, v, Fin.cons_zero, mul_zero]
      all_goals first | rfl | simp
    have e1 : runnerPos (v (Fin.succ (D.equivFin ⟨d, hd⟩))) t
        = ((t * d : ℝ) : UnitAddCircle) := by
      simp only [runnerPos, v, w, Fin.cons_succ, Equiv.symm_apply_apply]
      all_goals first | rfl | simp
    rw [e0, e1] at h1
    rw [dist_zero_left] at h1
    have hc : ((n + 1 : ℕ) : ℝ) = (n:ℝ) + 1 := by
      first | exact Nat.cast_succ n | push_cast; ring
    rw [hc] at h1
    exact h1
  by_cases htz : t = 0
  · refine ⟨1, one_pos, ?_⟩
    intro x y hxy _
    have h1 := key _ hxy
    have h2 := norm_le_abs_sub_int (t * |x - y|) 0
    rw [htz, zero_mul] at h1
    rw [htz, zero_mul, Int.cast_zero, sub_zero, abs_zero] at h2
    have hp : 0 < 1 / ((n:ℝ) + 1) := by positivity
    linarith
  · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 / (((n:ℝ) + 1) * t) := ⟨_, rfl⟩
    refine ⟨L, by rw [hL]; exact one_div_pos.mpr (mul_pos hK htp), ?_⟩
    intro x y hxy hmod
    have hdvd : ((n:ℤ) + 1) ∣ ⌊y / L⌋ - ⌊x / L⌋ := by
      first
        | exact Int.ModEq.dvd hmod
        | exact (Int.modEq_iff_dvd.mp hmod)
    obtain ⟨m, hm⟩ := hdvd
    have hX : x / L = ((n:ℝ) + 1) * t * x := by
      rw [hL, div_div_eq_mul_div, div_one]; ring
    have hY : y / L = ((n:ℝ) + 1) * t * y := by
      rw [hL, div_div_eq_mul_div, div_one]; ring
    have hmR : ((⌊y / L⌋ : ℤ) : ℝ) - ((⌊x / L⌋ : ℤ) : ℝ) = ((n:ℝ) + 1) * m := by
      have hc := congrArg (fun z : ℤ => (z : ℝ)) hm
      push_cast at hc
      linarith
    have a1 := Int.floor_le (x / L)
    have a2 := Int.lt_floor_add_one (x / L)
    have b1 := Int.floor_le (y / L)
    have b2 := Int.lt_floor_add_one (y / L)
    have e : (t * (y - x) - m) * ((n:ℝ) + 1)
        = (y / L - x / L) - (((⌊y / L⌋ : ℤ) : ℝ) - ((⌊x / L⌋ : ℤ) : ℝ)) := by
      rw [hmR, hX, hY]; ring
    have e2 : ((m:ℝ) - t * (y - x)) * ((n:ℝ) + 1)
        = -((t * (y - x) - m) * ((n:ℝ) + 1)) := by ring
    have core : |t * (y - x) - m| < 1 / ((n:ℝ) + 1) := by
      rw [abs_sub_lt_iff]
      constructor
      · rw [lt_div_iff₀ hK]; linarith
      · rw [lt_div_iff₀ hK]; linarith
    have hd := key _ hxy
    rcases abs_choice (x - y) with h | h
    · have h2 := norm_le_abs_sub_int (t * |x - y|) (-m)
      rw [h] at h2 hd
      rw [show t * (x - y) - ((-m : ℤ) : ℝ) = -(t * (y - x) - m) by push_cast; ring,
        abs_neg] at h2
      linarith
    · have h2 := norm_le_abs_sub_int (t * |x - y|) m
      rw [h] at h2 hd
      rw [show t * (-(x - y)) - (m : ℝ) = t * (y - x) - m by ring] at h2
      linarith
