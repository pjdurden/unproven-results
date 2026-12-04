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
/-- For any `n` nonzero real distances `a i` there is a measurable, periodic coloring of the
real line with colors `0, ..., n` such that `x` and `x + a i` always receive different colors. -/
def Result : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, a i ≠ 0) →
    ∃ c : ℝ → ℕ, Measurable c ∧ (∃ P : ℝ, 0 < P ∧ ∀ x, c (x + P) = c x) ∧
      (∀ x, c x ≤ n) ∧ ∀ x i, c (x + a i) ≠ c x

-- @@ Proof
lemma circ_le (y : ℝ) (z : ℤ) : ‖((y : ℝ) : UnitAddCircle)‖ ≤ |y - z| := by
  have h : ‖((y : ℝ) : UnitAddCircle)‖ = |y - round y| := by
    first
    | exact UnitAddCircle.norm_eq
    | (rw [AddCircle.norm_eq]; simp)
    | simp [AddCircle.norm_eq]
  rw [h]
  exact round_le y z

lemma dist_zero_runner (t y : ℝ) :
    dist (runnerPos 0 t) (runnerPos y t) = ‖((t * y : ℝ) : UnitAddCircle)‖ := by
  first
  | simp [runnerPos, dist_eq_norm]
  | (rw [dist_comm, dist_eq_norm]; simp [runnerPos])

lemma key (hyp : Hypothesis) (S : Finset ℝ) (h0 : (0 : ℝ) ∉ S) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ s ∈ S,
      (1 : ℝ) / ((S.card : ℝ) + 1) ≤ ‖((t * s : ℝ) : UnitAddCircle)‖ := by
  have hw : Function.Injective
      (fun j : Fin S.card => ((S.equivFin.symm j : S) : ℝ)) := by
    intro j1 j2 h
    exact S.equivFin.symm.injective (Subtype.ext h)
  have hv : Function.Injective
      (Fin.cons (0 : ℝ) (fun j : Fin S.card => ((S.equivFin.symm j : S) : ℝ)) :
        Fin (S.card + 1) → ℝ) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, hw⟩
    rintro ⟨j, hj⟩
    have hj' : ((S.equivFin.symm j : S) : ℝ) = 0 := hj
    have hm := (S.equivFin.symm j).2
    rw [hj'] at hm
    exact h0 hm
  obtain ⟨t, ht, hT⟩ := hyp (S.card + 1) _ hv 0
  refine ⟨t, ht, fun s hs => ?_⟩
  have hj := hT (Fin.succ (S.equivFin ⟨s, hs⟩)) (Fin.succ_ne_zero _)
  simp only [Fin.cons_zero, Fin.cons_succ, Equiv.symm_apply_apply] at hj
  have hc : ((S.card + 1 : ℕ) : ℝ) = (S.card : ℝ) + 1 := Nat.cast_succ _
  rw [hc, dist_zero_runner] at hj
  exact hj

theorem main : Hypothesis → Result := by
  intro hyp n a ha
  have h0 : (0 : ℝ) ∉ Finset.univ.image a := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact ha i hi
  obtain ⟨t, ht, hT⟩ := key hyp (Finset.univ.image a) h0
  have hcard : ((Finset.univ.image a).card : ℝ) ≤ n := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := a)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfar : ∀ i, (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖((t * a i : ℝ) : UnitAddCircle)‖ := by
    intro i
    refine le_trans ?_ (hT (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    apply one_div_le_one_div_of_le
    · positivity
    · linarith
  refine ⟨fun x => ⌊((n : ℝ) + 1) * Int.fract (t * x)⌋₊, ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable fun x : ℝ => t * x := by
      first
      | fun_prop
      | exact measurable_id.const_mul t
      | measurability
    have h2 : Measurable fun x : ℝ => Int.fract (t * x) := by
      first
      | exact h1.fract
      | exact measurable_fract.comp h1
      | measurability
    have h3 : Measurable fun x : ℝ => ((n : ℝ) + 1) * Int.fract (t * x) := by
      first
      | exact h2.const_mul _
      | fun_prop
      | measurability
    first
    | exact h3.nat_floor
    | exact Nat.measurable_floor.comp h3
    | measurability
  · rcases eq_or_lt_of_le ht with h0t | hpos
    · refine ⟨1, one_pos, fun x => ?_⟩
      subst h0t
      simp
    · refine ⟨1 / t, by positivity, fun x => ?_⟩
      show ⌊((n : ℝ) + 1) * Int.fract (t * (x + 1 / t))⌋₊
          = ⌊((n : ℝ) + 1) * Int.fract (t * x)⌋₊
      rw [mul_add, mul_one_div_cancel hpos.ne', Int.fract_add_one]
  · intro x
    show ⌊((n : ℝ) + 1) * Int.fract (t * x)⌋₊ ≤ n
    have hf0 := Int.fract_nonneg (t * x)
    have hf1 := Int.fract_lt_one (t * x)
    have hlt : ⌊((n : ℝ) + 1) * Int.fract (t * x)⌋₊ < n + 1 := by
      rw [Nat.floor_lt (mul_nonneg hN.le hf0)]
      push_cast
      exact mul_lt_of_lt_one_right hN hf1
    omega
  · intro x i heq
    have heq' : ⌊((n : ℝ) + 1) * Int.fract (t * (x + a i))⌋₊
        = ⌊((n : ℝ) + 1) * Int.fract (t * x)⌋₊ := heq
    have hNf : ∀ y : ℝ, 0 ≤ ((n : ℝ) + 1) * Int.fract y :=
      fun y => mul_nonneg hN.le (Int.fract_nonneg y)
    have hA1 := Nat.floor_le (hNf (t * (x + a i)))
    have hA2 := Nat.lt_floor_add_one (((n : ℝ) + 1) * Int.fract (t * (x + a i)))
    have hB1 := Nat.floor_le (hNf (t * x))
    have hB2 := Nat.lt_floor_add_one (((n : ℝ) + 1) * Int.fract (t * x))
    rw [heq'] at hA1 hA2
    have hd : |((n : ℝ) + 1) * Int.fract (t * (x + a i))
        - ((n : ℝ) + 1) * Int.fract (t * x)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have hlt : |Int.fract (t * (x + a i)) - Int.fract (t * x)| < 1 / ((n : ℝ) + 1) := by
      first
      | rw [lt_div_iff₀ hN]
      | rw [lt_div_iff hN]
      calc |Int.fract (t * (x + a i)) - Int.fract (t * x)| * ((n : ℝ) + 1)
          = |((n : ℝ) + 1) * Int.fract (t * (x + a i))
              - ((n : ℝ) + 1) * Int.fract (t * x)| := by
            rw [← mul_sub, abs_mul, abs_of_pos hN, mul_comm]
        _ < 1 := hd
    have hz : t * a i - ((⌊t * (x + a i)⌋ - ⌊t * x⌋ : ℤ) : ℝ)
        = Int.fract (t * (x + a i)) - Int.fract (t * x) := by
      unfold Int.fract
      push_cast
      ring
    have h1 := hfar i
    have h2 := circ_le (t * a i) (⌊t * (x + a i)⌋ - ⌊t * x⌋)
    rw [hz] at h2
    linarith
