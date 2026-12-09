-- @@ Hyp
/-- A digit sequence `d : ℕ → Fin b` can be computed in real time: a multi-stack
machine (Mathlib's `Turing.TM2`, with finitely many stacks, finite stack alphabets,
finitely many labels and a finite internal state) runs from the start configuration,
where every stack is empty. It never halts, and right after step `n + 1` its
internal state shows the `n`-th digit. So it prints exactly one digit per step. -/
def RealTimeComputableSeq (b : ℕ) (d : ℕ → Fin b) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
    (Γ : K → Type) (_ : ∀ k, Fintype (Γ k))
    (Λ : Type) (_ : Fintype Λ) (σ : Type) (_ : Fintype σ)
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (q₀ : Λ) (v₀ : σ) (out : σ → Fin b)
    (c : ℕ → Turing.TM2.Cfg Γ Λ σ),
      c 0 = ⟨some q₀, v₀, fun _ => []⟩ ∧
      ∀ n, Turing.TM2.step M (c n) = some (c (n + 1)) ∧ out (c (n + 1)).var = d n

/-- A real number `x` can be computed in real time in base `b` if some base-`b`
expansion of its fractional part has a digit sequence that can be computed in
real time. -/
def RealTimeComputableReal (b : ℕ) (x : ℝ) : Prop :=
  ∃ d : ℕ → Fin b, RealTimeComputableSeq b d ∧
    HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract x)

/-- Hartmanis–Stearns conjecture: every real number that can be computed in real
time in some base `b ≥ 2` is either rational or transcendental. -/
def Hypothesis : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, RealTimeComputableReal b x →
    (∃ q : ℚ, x = (q : ℝ)) ∨ Transcendental ℚ x

-- @@ Stmt
def Result : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ → Fin b, RealTimeComputableSeq b d →
    ∀ x : ℝ, IsAlgebraic ℚ x →
      HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) (Int.fract x) →
      ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → d (n + p) = d n

-- @@ Proof
def tailSeq (b : ℕ) (d : ℕ → Fin b) (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n + 1 => (b : ℝ) * tailSeq b d y n - ((d n : ℕ) : ℝ)

lemma geom_hasSum (b : ℕ) (hb : 2 ≤ b) :
    HasSum (fun k : ℕ => ((b : ℝ) - 1) / (b : ℝ) ^ (k + 1)) 1 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < b).ne'
  have hb1 : (b : ℝ) - 1 ≠ 0 := by
    intro h
    linarith
  have hr0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  have hr1 : (1 : ℝ) / (b : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (((b : ℝ) - 1) / (b : ℝ))
  have hu : ((b : ℝ) - 1) / (b : ℝ) = 1 - 1 / (b : ℝ) := by
    rw [sub_div, div_self hb0]
  have hu0 : (1 : ℝ) - 1 / (b : ℝ) ≠ 0 := by
    rw [← hu]
    exact div_ne_zero hb1 hb0
  rw [hu, mul_inv_cancel₀ hu0] at hg
  convert hg using 1
  funext k
  have hbk : (b : ℝ) ^ k ≠ 0 := pow_ne_zero _ hb0
  rw [← hu, one_div_pow, pow_succ]
  first
    | (rw [div_mul_div_comm, mul_one, mul_comm (b : ℝ) ((b : ℝ) ^ k)]; done)
    | (field_simp; done)
    | (field_simp; ring)

lemma tail_hasSum (b : ℕ) (hb : 2 ≤ b) (d : ℕ → Fin b) (y : ℝ)
    (hy : HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) y) :
    ∀ n, HasSum (fun k => ((d (n + k) : ℕ) : ℝ) / (b : ℝ) ^ (k + 1))
      (tailSeq b d y n) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < b).ne'
  intro n
  induction n with
  | zero =>
    show HasSum (fun k => ((d (0 + k) : ℕ) : ℝ) / (b : ℝ) ^ (k + 1)) y
    simp only [zero_add]
    exact hy
  | succ n ih =>
    have h1 := (hasSum_nat_add_iff' 1).mpr ih
    have h2 := h1.mul_left (b : ℝ)
    have hfun : ∀ k : ℕ, ((d (n + 1 + k) : ℕ) : ℝ) / (b : ℝ) ^ (k + 1)
        = (b : ℝ) * (((d (n + (k + 1)) : ℕ) : ℝ) / (b : ℝ) ^ (k + 1 + 1)) := by
      intro k
      rw [show n + 1 + k = n + (k + 1) by omega]
      first
        | (field_simp; done)
        | (field_simp; ring)
        | (rw [pow_succ]; field_simp)
    have hval : tailSeq b d y (n + 1) = (b : ℝ) * (tailSeq b d y n -
        ∑ i ∈ Finset.range 1, ((d (n + i) : ℕ) : ℝ) / (b : ℝ) ^ (i + 1)) := by
      rw [Finset.sum_range_one]
      show (b : ℝ) * tailSeq b d y n - ((d n : ℕ) : ℝ) = _
      simp only [add_zero, zero_add, pow_one]
      first
        | (field_simp; done)
        | (field_simp; ring)
        | ring
    rw [hval, funext hfun]
    exact h2

lemma tail_bounds (b : ℕ) (hb : 2 ≤ b) (d : ℕ → Fin b) (y : ℝ)
    (hy : HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) y) :
    ∀ n, 0 ≤ tailSeq b d y n ∧ tailSeq b d y n ≤ 1 := by
  intro n
  have hT := tail_hasSum b hb d y hy n
  have hG := geom_hasSum b hb
  constructor
  · refine hasSum_le ?_ hasSum_zero hT
    intro k
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  · refine hasSum_le ?_ hT hG
    intro k
    have h1 : (d (n + k) : ℕ) + 1 ≤ b := by
      have := (d (n + k)).isLt
      omega
    have h2 : ((d (n + k) : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
      have : ((d (n + k) : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
      linarith
    show ((d (n + k) : ℕ) : ℝ) / (b : ℝ) ^ (k + 1) ≤ ((b : ℝ) - 1) / (b : ℝ) ^ (k + 1)
    first
      | (gcongr; done)
      | (gcongr; exact h2)
      | exact div_le_div_of_nonneg_right h2 (by positivity)

lemma tail_int (b : ℕ) (d : ℕ → Fin b) (y : ℝ) (m : ℕ) (z : ℤ)
    (hz : (m : ℝ) * y = z) :
    ∀ n, ∃ w : ℤ, (m : ℝ) * tailSeq b d y n = w := by
  intro n
  induction n with
  | zero => exact ⟨z, hz⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(b : ℤ) * w - (m : ℤ) * ((d n : ℕ) : ℤ), ?_⟩
    show (m : ℝ) * ((b : ℝ) * tailSeq b d y n - ((d n : ℕ) : ℝ)) = _
    push_cast
    linear_combination (b : ℝ) * hw

lemma stuck_one (b : ℕ) (d : ℕ → Fin b) (y : ℝ)
    (hbd : ∀ n, 0 ≤ tailSeq b d y n ∧ tailSeq b d y n ≤ 1)
    (j : ℕ) (h : tailSeq b d y j = 1) :
    tailSeq b d y (j + 1) = 1 ∧ (d j : ℕ) + 1 = b := by
  have ej : tailSeq b d y (j + 1) = (b : ℝ) * tailSeq b d y j - ((d j : ℕ) : ℝ) := rfl
  have hdj : (d j : ℕ) + 1 ≤ b := by
    have := (d j).isLt
    omega
  have hdj' : ((d j : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hdj
  have hle := (hbd (j + 1)).2
  rw [h, mul_one] at ej
  have h1 : tailSeq b d y (j + 1) = 1 := by linarith
  refine ⟨h1, ?_⟩
  have : ((d j : ℕ) : ℝ) + 1 = (b : ℝ) := by linarith
  exact_mod_cast this

lemma step_eq (b : ℕ) (d : ℕ → Fin b) (y : ℝ)
    (hbd : ∀ n, 0 ≤ tailSeq b d y n ∧ tailSeq b d y n ≤ 1)
    (i j : ℕ) (he : tailSeq b d y i = tailSeq b d y j)
    (hi : tailSeq b d y (i + 1) < 1) (hj : tailSeq b d y (j + 1) < 1) :
    d i = d j ∧ tailSeq b d y (i + 1) = tailSeq b d y (j + 1) := by
  have ei : tailSeq b d y (i + 1) = (b : ℝ) * tailSeq b d y i - ((d i : ℕ) : ℝ) := rfl
  have ej : tailSeq b d y (j + 1) = (b : ℝ) * tailSeq b d y j - ((d j : ℕ) : ℝ) := rfl
  have hbt : (b : ℝ) * tailSeq b d y i = (b : ℝ) * tailSeq b d y j := by rw [he]
  have hi0 := (hbd (i + 1)).1
  have hj0 := (hbd (j + 1)).1
  have h1 : ((d i : ℕ) : ℝ) < ((d j : ℕ) : ℝ) + 1 := by linarith
  have h2 : ((d j : ℕ) : ℝ) < ((d i : ℕ) : ℝ) + 1 := by linarith
  have h1' : (d i : ℕ) < (d j : ℕ) + 1 := by exact_mod_cast h1
  have h2' : (d j : ℕ) < (d i : ℕ) + 1 := by exact_mod_cast h2
  have hv : (d i : ℕ) = (d j : ℕ) := by omega
  have hd : d i = d j := Fin.ext hv
  refine ⟨hd, ?_⟩
  rw [ei, ej, hbt, hd]

lemma periodic_of_eq (b : ℕ) (d : ℕ → Fin b) (y : ℝ)
    (hbd : ∀ n, 0 ≤ tailSeq b d y n ∧ tailSeq b d y n ≤ 1)
    (hlt : ∀ n, tailSeq b d y n < 1) (i j : ℕ) (hij : i < j)
    (he : tailSeq b d y i = tailSeq b d y j) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → d (n + p) = d n := by
  have key : ∀ k, tailSeq b d y (i + k) = tailSeq b d y (j + k) := by
    intro k
    induction k with
    | zero => simpa using he
    | succ k ih =>
      have h := (step_eq b d y hbd (i + k) (j + k) ih (hlt _) (hlt _)).2
      rw [show i + (k + 1) = i + k + 1 by omega, show j + (k + 1) = j + k + 1 by omega]
      exact h
  refine ⟨i, j - i, by omega, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show i + k + (j - i) = j + k by omega]
  exact (step_eq b d y hbd (i + k) (j + k) (key k) (hlt _) (hlt _)).1.symm

lemma eventually_periodic_of_rat (b : ℕ) (hb : 2 ≤ b) (d : ℕ → Fin b) (y : ℝ)
    (hy : HasSum (fun n => ((d n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) y)
    (m : ℕ) (hm : 0 < m) (z : ℤ) (hz : (m : ℝ) * y = z) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → d (n + p) = d n := by
  have hbd := tail_bounds b hb d y hy
  by_cases hA : ∃ j, tailSeq b d y j = 1
  · obtain ⟨j, hj⟩ := hA
    have hall : ∀ k, tailSeq b d y (j + k) = 1 := by
      intro k
      induction k with
      | zero => simpa using hj
      | succ k ih =>
        rw [show j + (k + 1) = j + k + 1 by omega]
        exact (stuck_one b d y hbd (j + k) ih).1
    refine ⟨j, 1, Nat.one_pos, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e1 := (stuck_one b d y hbd (j + k) (hall k)).2
    have h2 : tailSeq b d y (j + k + 1) = 1 := by
      rw [show j + k + 1 = j + (k + 1) by omega]
      exact hall (k + 1)
    have e2 := (stuck_one b d y hbd (j + k + 1) h2).2
    apply Fin.ext
    omega
  · push_neg at hA
    have hlt : ∀ n, tailSeq b d y n < 1 := fun n => lt_of_le_of_ne (hbd n).2 (hA n)
    have hint := tail_int b d y m z hz
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmaps : Set.MapsTo (fun n => ⌊(m : ℝ) * tailSeq b d y n⌋) Set.univ
        (Set.Icc (0 : ℤ) (m : ℤ)) := by
      intro n _
      obtain ⟨w, hw⟩ := hint n
      have h0 := (hbd n).1
      have h1 := (hbd n).2
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hw0 : (0 : ℝ) ≤ (w : ℝ) := by
        rw [← hw]
        exact mul_nonneg hm0 h0
      have hw1 : (w : ℝ) ≤ (m : ℝ) := by
        rw [← hw]
        nlinarith
      have hw0' : (0 : ℤ) ≤ w := by exact_mod_cast hw0
      have hw1' : w ≤ (m : ℤ) := by exact_mod_cast hw1
      show ⌊(m : ℝ) * tailSeq b d y n⌋ ∈ Set.Icc (0 : ℤ) (m : ℤ)
      rw [hw, Int.floor_intCast]
      exact Set.mem_Icc.mpr ⟨hw0', hw1'⟩
    have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
    obtain ⟨i, -, j, -, hij, hf⟩ :=
      hinf.exists_ne_map_eq_of_mapsTo hmaps (Set.finite_Icc _ _)
    have he : tailSeq b d y i = tailSeq b d y j := by
      have hf' : ⌊(m : ℝ) * tailSeq b d y i⌋ = ⌊(m : ℝ) * tailSeq b d y j⌋ := hf
      obtain ⟨wi, hwi⟩ := hint i
      obtain ⟨wj, hwj⟩ := hint j
      rw [hwi, hwj, Int.floor_intCast, Int.floor_intCast] at hf'
      apply mul_left_cancel₀ hm'
      rw [hwi, hwj, hf']
    rcases lt_or_gt_of_ne hij with h | h
    · exact periodic_of_eq b d y hbd hlt i j h he
    · exact periodic_of_eq b d y hbd hlt j i h he.symm

theorem main : Hypothesis → Result := by
  intro H b hb d hd x hx hs
  have hr : RealTimeComputableReal b x := ⟨d, hd, hs⟩
  rcases H b hb x hr with ⟨q, rfl⟩ | ht
  · have hq : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
      first
        | exact_mod_cast Rat.mul_den_eq_num q
        | (have h0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz; rw [Rat.cast_def]; field_simp)
    refine eventually_periodic_of_rat b hb d _ hs q.den (Nat.pos_of_ne_zero q.den_nz)
      (q.num - (q.den : ℤ) * ⌊(q : ℝ)⌋) ?_
    have hf : Int.fract (q : ℝ) = (q : ℝ) - ⌊(q : ℝ)⌋ := rfl
    rw [hf]
    push_cast
    linear_combination hq
  · exact absurd hx ht
