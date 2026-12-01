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
/-- Color of the point `x` when the line is cut into consecutive intervals of width `L`
which are colored cyclically with `m + 1` colors. -/
def stripeColor (L : ℝ) (m : ℕ) (x : ℝ) : ℤ := ⌊x / L⌋ % ((m : ℤ) + 1)

/-- For every finite set `D` of `n` positive distances there is a stripe width `L > 0` such
that the cyclic striped coloring of the real line with `n + 1` colors never gives the same
color to two points whose distance lies in `D`. -/
def Result : Prop :=
  ∀ D : Finset ℝ, (∀ d ∈ D, 0 < d) →
    ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ, |x - y| ∈ D →
      stripeColor L D.card x ≠ stripeColor L D.card y

-- @@ Proof
lemma norm_coe_unit (s : ℝ) : ‖((s : ℝ) : UnitAddCircle)‖ = |s - round s| := by
  rw [AddCircle.norm_eq]
  simp

lemma key_lemma (H : Hypothesis) (D : Finset ℝ) (hpos : ∀ d ∈ D, 0 < d) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ d ∈ D, 1 / ((D.card : ℝ) + 1) ≤ |t * d - round (t * d)| := by
  have hv : Function.Injective
      (Fin.cons (0 : ℝ) (fun j : Fin D.card => ((D.equivFin.symm j : D) : ℝ)) :
        Fin (D.card + 1) → ℝ) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj⟩
      exact (hpos _ (D.equivFin.symm j).2).ne' hj
    · intro a b h
      exact D.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨t, ht0, ht⟩ := H (D.card + 1) _ hv 0
  refine ⟨t, ht0, fun d hd => ?_⟩
  have h1 := ht (D.equivFin ⟨d, hd⟩).succ (Fin.succ_ne_zero _)
  simp only [Fin.cons_zero, Fin.cons_succ, Equiv.symm_apply_apply] at h1
  have hz : runnerPos 0 t = 0 := by
    show ((t * 0 : ℝ) : UnitAddCircle) = 0
    rw [mul_zero]
    first
      | rfl
      | simp
  rw [hz, dist_zero_left] at h1
  unfold runnerPos at h1
  rw [norm_coe_unit] at h1
  have hc : ((D.card + 1 : ℕ) : ℝ) = (D.card : ℝ) + 1 := by norm_num
  rw [hc] at h1
  exact h1

lemma close_of_same_color (n : ℕ) (A B : ℝ)
    (h : ⌊A⌋ % ((n : ℤ) + 1) = ⌊B⌋ % ((n : ℤ) + 1)) :
    ∃ m : ℤ, |A - B + ((n : ℝ) + 1) * m| < 1 := by
  obtain ⟨m, hm⟩ := Int.ModEq.dvd (show Int.ModEq ((n : ℤ) + 1) ⌊A⌋ ⌊B⌋ from h)
  refine ⟨m, ?_⟩
  have hmR : ((⌊B⌋ : ℤ) : ℝ) - ((⌊A⌋ : ℤ) : ℝ) = ((n : ℝ) + 1) * (m : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hm
    push_cast at this
    linarith
  have h1 := Int.floor_le A
  have h2 := Int.lt_floor_add_one A
  have h3 := Int.floor_le B
  have h4 := Int.lt_floor_add_one B
  rw [abs_lt]
  constructor <;> linarith

theorem main : Hypothesis → Result := by
  intro H D hpos
  obtain ⟨t, ht0, key⟩ := key_lemma H D hpos
  have hN : (0 : ℝ) < (D.card : ℝ) + 1 := by positivity
  rcases eq_or_lt_of_le ht0 with ht | ht
  · refine ⟨1, one_pos, fun x y hxy => ?_⟩
    exfalso
    have hk := key _ hxy
    have h2 : |(0 : ℝ) * |x - y| - round ((0 : ℝ) * |x - y|)| = 0 := by simp
    rw [← ht, h2] at hk
    have : 0 < 1 / ((D.card : ℝ) + 1) := by positivity
    linarith
  · refine ⟨1 / (((D.card : ℝ) + 1) * t), one_div_pos.mpr (mul_pos hN ht),
      fun x y hxy => ?_⟩
    intro hc
    unfold stripeColor at hc
    have hx : x / (1 / (((D.card : ℝ) + 1) * t)) = ((D.card : ℝ) + 1) * t * x := by
      rw [one_div, div_inv_eq_mul]; ring
    have hy : y / (1 / (((D.card : ℝ) + 1) * t)) = ((D.card : ℝ) + 1) * t * y := by
      rw [one_div, div_inv_eq_mul]; ring
    rw [hx, hy] at hc
    obtain ⟨m, hm⟩ := close_of_same_color D.card _ _ hc
    have hm' : ((D.card : ℝ) + 1) * |t * (x - y) + m| < 1 := by
      have e2 : |((D.card : ℝ) + 1) * (t * (x - y) + m)|
          = ((D.card : ℝ) + 1) * |t * (x - y) + m| := by
        rw [abs_mul, abs_of_pos hN]
      rw [← e2]
      convert hm using 2
      ring
    have hk := key _ hxy
    have hle : |t * |x - y| - round (t * |x - y|)| ≤ |t * (x - y) + m| := by
      rcases abs_choice (x - y) with h | h
      · rw [h]
        have := round_le (t * (x - y)) (-m)
        rw [show t * (x - y) - ((-m : ℤ) : ℝ) = t * (x - y) + m by push_cast; ring] at this
        exact this
      · rw [h]
        have := round_le (t * (-(x - y))) m
        rw [show t * (-(x - y)) - (m : ℝ) = -(t * (x - y) + m) by ring, abs_neg] at this
        exact this
    have hmul := mul_le_mul_of_nonneg_left (hk.trans hle) hN.le
    have e : ((D.card : ℝ) + 1) * (1 / ((D.card : ℝ) + 1)) = 1 := by field_simp
    rw [e] at hmul
    linarith
