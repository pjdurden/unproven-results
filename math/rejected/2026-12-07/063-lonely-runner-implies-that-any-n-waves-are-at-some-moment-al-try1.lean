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
/-- For any `n` nonzero real frequencies (repetitions and signs allowed), some time `t ≥ 0`
puts every wave `cos (2π aᵢ t)` at or below `cos (2π / (n+1))`. -/
def Result : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, a i ≠ 0) →
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin n,
      Real.cos (2 * Real.pi * (a i * t)) ≤ Real.cos (2 * Real.pi / ((n : ℝ) + 1))

-- @@ Proof
lemma cos_le_of_le_norm (x δ : ℝ) (hδ : 0 ≤ δ) (h : δ ≤ ‖(x : UnitAddCircle)‖) :
    Real.cos (2 * Real.pi * x) ≤ Real.cos (2 * Real.pi * δ) := by
  rw [AddCircle.norm_eq] at h
  simp only [inv_one, one_mul, mul_one] at h
  have hr : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |x - round x|) := by
    have e1 : 2 * Real.pi * x
        = 2 * Real.pi * (x - round x) + ((round x : ℤ) : ℝ) * (2 * Real.pi) := by ring
    rw [e1, Real.cos_add_int_mul_two_pi]
    rcases abs_cases (x - round x) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.cos_neg]
  rw [hcos]
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact mul_nonneg h2pi hδ
  · have := mul_le_mul_of_nonneg_left hr h2pi
    linarith
  · exact mul_le_mul_of_nonneg_left h h2pi

theorem main : Hypothesis → Result := by
  intro H n a ha
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset ℝ, s = Finset.univ.image a := ⟨_, rfl⟩
  have hs0 : ∀ x ∈ s, x ≠ 0 := by
    intro x hx
    rw [hs, Finset.mem_image] at hx
    obtain ⟨i, _, hi⟩ := hx
    rw [← hi]
    exact ha i
  let v : Fin (s.card + 1) → ℝ := Fin.cons (0 : ℝ) (fun j => s.orderEmbOfFin rfl j)
  have hv : Function.Injective v := by
    refine Fin.cons_injective_iff.mpr ⟨?_, (s.orderEmbOfFin rfl).injective⟩
    rintro ⟨j, hj⟩
    exact hs0 _ (Finset.orderEmbOfFin_mem s rfl j) hj
  obtain ⟨t, ht0, ht⟩ := H (s.card + 1) v hv 0
  have hcard : s.card ≤ n := by
    rw [hs]
    exact Finset.card_image_le.trans (by simp)
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((s.card + 1 : ℕ) : ℝ) := by
    push_cast
    apply one_div_le_one_div_of_le
    · positivity
    · have : (s.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith
  refine ⟨t, ht0, fun i => ?_⟩
  have hai : a i ∈ s := by
    rw [hs]
    exact Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hrange : a i ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr hai
  obtain ⟨j, hj⟩ := hrange
  have hd := ht j.succ (Fin.succ_ne_zero j)
  have hv0 : v 0 = 0 := by simp [v]
  have hvj : v j.succ = a i := by
    rw [← hj]
    simp [v]
  rw [hv0, hvj] at hd
  simp only [runnerPos] at hd
  have hdist : dist (((t * 0 : ℝ)) : UnitAddCircle) ((t * a i : ℝ) : UnitAddCircle)
      = ‖((t * a i : ℝ) : UnitAddCircle)‖ := by
    rw [mul_zero, show ((0 : ℝ) : UnitAddCircle) = 0 from by first | simp | rfl,
      dist_comm, dist_zero_right]
  have key : 1 / ((n : ℝ) + 1) ≤ ‖((t * a i : ℝ) : UnitAddCircle)‖ :=
    h1.trans (hd.trans_eq hdist)
  have hcos := cos_le_of_le_norm (t * a i) (1 / ((n : ℝ) + 1)) (by positivity) key
  rw [mul_comm (a i) t]
  have e2 : 2 * Real.pi / ((n : ℝ) + 1) = 2 * Real.pi * (1 / ((n : ℝ) + 1)) := by ring
  rw [e2]
  exact hcos
