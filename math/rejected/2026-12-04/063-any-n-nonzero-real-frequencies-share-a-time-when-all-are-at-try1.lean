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
/-- For any `n` nonzero real frequencies there is a time at which every multiple `t * a i`
is at distance at least `1 / (n + 1)` from the nearest integer. -/
def Result : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, a i ≠ 0) →
    ∃ t : ℝ, ∀ i, (1 : ℝ) / ((n : ℝ) + 1) ≤ |t * a i - round (t * a i)|

-- @@ Proof
theorem norm_coe_unit (x : ℝ) : ‖((x : ℝ) : UnitAddCircle)‖ = |x - round x| := by
  show ‖((x : ℝ) : AddCircle (1 : ℝ))‖ = _
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]

theorem norm_coe_neg (x : ℝ) :
    ‖((-x : ℝ) : UnitAddCircle)‖ = ‖((x : ℝ) : UnitAddCircle)‖ := by
  have h : ((-x : ℝ) : UnitAddCircle) = -((x : ℝ) : UnitAddCircle) := by
    first
    | exact AddCircle.coe_neg
    | rfl
    | exact QuotientAddGroup.mk_neg _ _
  rw [h, norm_neg]

theorem frac_abs (t a : ℝ) :
    |t * |a| - round (t * |a|)| = |t * a - round (t * a)| := by
  rw [← norm_coe_unit, ← norm_coe_unit]
  rcases abs_choice a with h | h
  · rw [h]
  · rw [h, mul_neg, norm_coe_neg]

theorem dist_runner_zero (s t : ℝ) :
    dist (runnerPos 0 t) (runnerPos s t) = |t * s - round (t * s)| := by
  have h1 : runnerPos 0 t = 0 := by
    unfold runnerPos
    rw [mul_zero]
    first
    | rfl
    | exact AddCircle.coe_zero
    | exact QuotientAddGroup.mk_zero _
  rw [h1, dist_comm, dist_zero_right]
  unfold runnerPos
  exact norm_coe_unit (t * s)

theorem main : Hypothesis → Result := by
  intro h n a ha
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, S = Finset.univ.image (fun i => |a i|) := ⟨_, rfl⟩
  have hm : S.card ≤ n := by
    rw [hS]
    exact Finset.card_image_le.trans (by simp)
  have h0 : (0 : ℝ) ∉ S := by
    intro hmem
    rw [hS, Finset.mem_image] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    exact ha i (abs_eq_zero.mp hi)
  have hv : Function.Injective
      (Fin.cons (0 : ℝ) (fun j => ((S.equivFin.symm j : S) : ℝ)) : Fin (S.card + 1) → ℝ) := by
    apply (Fin.cons_injective_iff).mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj⟩
      apply h0
      rw [← hj]
      exact (S.equivFin.symm j).2
    · intro x y hxy
      exact S.equivFin.symm.injective (Subtype.ext hxy)
  obtain ⟨t, -, ht⟩ := h (S.card + 1)
    (Fin.cons (0 : ℝ) (fun j => ((S.equivFin.symm j : S) : ℝ))) hv 0
  refine ⟨t, fun i => ?_⟩
  have hmem : |a i| ∈ S := by
    rw [hS]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have key := ht (S.equivFin ⟨|a i|, hmem⟩).succ (Fin.succ_ne_zero _)
  have hval : ((S.equivFin.symm (S.equivFin ⟨|a i|, hmem⟩) : S) : ℝ) = |a i| := by
    simp
  simp only [Fin.cons_succ, Fin.cons_zero] at key
  rw [hval, dist_runner_zero, frac_abs] at key
  have hcard : (S.card : ℝ) ≤ n := by exact_mod_cast hm
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((S.card + 1 : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le
    · positivity
    · push_cast
      linarith
  exact le_trans hle key
