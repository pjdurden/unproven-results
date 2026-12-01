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
/-- For any `n` nonzero reals `d i` and any `m ≥ 2` there is a common dilation `t` such that
each `t * d i` stays at distance at least `1 / (b * (m * n + 1))` from every fraction `a / b`
with denominator `1 ≤ b ≤ m` (Dirichlet's bound `1 / (b * (m + 1))`, which is sharp for one
number, degraded only to `m * n + 1` for `n` numbers at once). -/
def Result : Prop :=
  ∀ (n m : ℕ), 2 ≤ m → ∀ d : Fin n → ℝ, (∀ i, d i ≠ 0) →
    ∃ t : ℝ, ∀ i : Fin n, ∀ b : ℕ, 1 ≤ b → b ≤ m → ∀ a : ℤ,
      1 / ((b : ℝ) * (((m * n : ℕ) : ℝ) + 1)) ≤ |t * d i - (a : ℝ) / (b : ℝ)|

-- @@ Proof
lemma dist_runnerPos_zero (t x : ℝ) :
    dist (runnerPos 0 t) (runnerPos x t) = |t * x - round (t * x)| := by
  rw [dist_comm, dist_eq_norm]
  have h0 : runnerPos 0 t = 0 := by
    first
      | simp [runnerPos]
      | (show (((t * 0 : ℝ)) : UnitAddCircle) = 0; rw [mul_zero]; rfl)
  rw [h0, sub_zero]
  show ‖((t * x : ℝ) : UnitAddCircle)‖ = _
  first
    | exact UnitAddCircle.norm_eq
    | (rw [AddCircle.norm_eq]; simp)

lemma key (h : Hypothesis) (S : Finset ℝ) (hS : (0 : ℝ) ∉ S) :
    ∃ t : ℝ, ∀ s ∈ S, ∀ a : ℤ, 1 / ((S.card : ℝ) + 1) ≤ |t * s - a| := by
  unfold Hypothesis at h
  let v : Fin (S.card + 1) → ℝ :=
    Fin.cons (0 : ℝ) (fun j => ((S.equivFin.symm j : S) : ℝ))
  have hv0 : v 0 = 0 := by
    first | rfl | exact Fin.cons_zero | simp [v]
  have hvs : ∀ j : Fin S.card, v j.succ = ((S.equivFin.symm j : S) : ℝ) := by
    intro j
    first | rfl | exact Fin.cons_succ | simp [v]
  have hne : ∀ j : Fin S.card, v j.succ ≠ 0 := by
    intro j hj
    rw [hvs] at hj
    have hm := (S.equivFin.symm j).2
    rw [hj] at hm
    exact hS hm
  have hv : Function.Injective v := by
    intro x y hxy
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => rfl
      | succ j => exact absurd (hxy.symm.trans hv0) (hne j)
    | succ i =>
      induction y using Fin.cases with
      | zero => exact absurd (hxy.trans hv0) (hne i)
      | succ j =>
        rw [hvs, hvs] at hxy
        have hij := S.equivFin.symm.injective (Subtype.ext hxy)
        rw [hij]
  obtain ⟨t, -, ht⟩ := h (S.card + 1) v hv 0
  refine ⟨t, fun s hs a => ?_⟩
  have h1 := ht (S.equivFin ⟨s, hs⟩).succ (Fin.succ_ne_zero _)
  rw [hv0, hvs, Equiv.symm_apply_apply, dist_runnerPos_zero] at h1
  have h3 : (((S.card + 1 : ℕ)) : ℝ) = (S.card : ℝ) + 1 := Nat.cast_succ _
  first
    | (rw [h3] at h1; exact h1.trans (round_le (t * s) a))
    | (push_cast at h1; exact h1.trans (round_le (t * s) a))

theorem main : Hypothesis → Result := by
  intro h n m _hm d hd
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℝ, S = (Finset.univ : Finset (Fin n × Fin m)).image
      (fun p => (((p.2 : ℕ) : ℝ) + 1) * d p.1) := ⟨_, rfl⟩
  have hS0 : (0 : ℝ) ∉ S := by
    intro h0
    rw [hSdef, Finset.mem_image] at h0
    obtain ⟨p, -, hp⟩ := h0
    have hpos : (((p.2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    exact mul_ne_zero hpos (hd p.1) hp
  have hcard : S.card ≤ m * n := by
    rw [hSdef]
    refine Finset.card_image_le.trans ?_
    first
      | (rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])
      | (simp [Finset.card_univ, Fintype.card_prod, mul_comm])
  obtain ⟨t, ht⟩ := key h S hS0
  refine ⟨t, fun i b hb1 hbm a => ?_⟩
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hb0 : (b : ℝ) ≠ 0 := hbpos.ne'
  have hmem : (b : ℝ) * d i ∈ S := by
    rw [hSdef, Finset.mem_image]
    refine ⟨(i, ⟨b - 1, by omega⟩), Finset.mem_univ _, ?_⟩
    show (((b - 1 : ℕ) : ℝ) + 1) * d i = (b : ℝ) * d i
    rw [Nat.cast_sub hb1, Nat.cast_one, sub_add_cancel]
  have h1 := ht _ hmem a
  have hc : (S.card : ℝ) + 1 ≤ ((m * n : ℕ) : ℝ) + 1 := by
    have : (S.card : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hcard
    linarith
  have h2 : 1 / (((m * n : ℕ) : ℝ) + 1) ≤ |t * ((b : ℝ) * d i) - a| :=
    le_trans (one_div_le_one_div_of_le (by positivity) hc) h1
  have h3 : t * ((b : ℝ) * d i) - a = (t * d i - (a : ℝ) / b) * b := by
    first
      | (field_simp; ring)
      | field_simp
      | (rw [sub_mul, div_mul_cancel₀ _ hb0]; ring)
  rw [h3, abs_mul, abs_of_pos hbpos] at h2
  have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((m * n : ℕ) : ℝ) + 1)).mp h2
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ |t * d i - (a : ℝ) / b| * b * (((m * n : ℕ) : ℝ) + 1) := h4
    _ = |t * d i - (a : ℝ) / b| * (b * (((m * n : ℕ) : ℝ) + 1)) := by ring
