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
/-- For every finite set `D` of positive reals, the real line admits a coloring with
`|D| + 1` colors in which any two points at a distance belonging to `D` get different
colors: the distance graph `G(ℝ, D)` has chromatic number at most `|D| + 1`. -/
def Result : Prop :=
  ∀ (D : Finset ℝ), (∀ d ∈ D, 0 < d) →
    ∃ c : ℝ → Fin (D.card + 1), ∀ x y : ℝ, |x - y| ∈ D → c x ≠ c y

-- @@ Proof
lemma floor_close {K : ℝ} (hK : 0 < K) (a b : ℝ)
    (h : ⌊K * Int.fract a⌋₊ = ⌊K * Int.fract b⌋₊) :
    ‖((a - b : ℝ) : UnitAddCircle)‖ < 1 / K := by
  have ha0 : 0 ≤ K * Int.fract a := mul_nonneg hK.le (Int.fract_nonneg a)
  have hb0 : 0 ≤ K * Int.fract b := mul_nonneg hK.le (Int.fract_nonneg b)
  have h1 := Nat.floor_le ha0
  have h2 := Nat.lt_floor_add_one (K * Int.fract a)
  have h3 := Nat.floor_le hb0
  have h4 := Nat.lt_floor_add_one (K * Int.fract b)
  rw [h] at h1 h2
  have hab : |Int.fract a - Int.fract b| * K < 1 := by
    have e : |Int.fract a - Int.fract b| * K = |K * Int.fract a - K * Int.fract b| := by
      rw [← mul_sub, abs_mul, abs_of_pos hK, mul_comm]
    rw [e, abs_sub_lt_iff]
    constructor <;> linarith
  have hfr : |Int.fract a - Int.fract b| < 1 / K := by
    rw [lt_div_iff₀ hK]
    exact hab
  have hn : ‖((a - b : ℝ) : UnitAddCircle)‖ = |(a - b) - (round (a - b) : ℝ)| := by
    rw [AddCircle.norm_eq]
    simp
  rw [hn]
  calc |(a - b) - (round (a - b) : ℝ)| ≤ |(a - b) - ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| := round_le _ _
    _ = |Int.fract a - Int.fract b| := by
        congr 1
        have := Int.floor_add_fract a
        have := Int.floor_add_fract b
        push_cast
        linarith
    _ < 1 / K := hfr

theorem main : Hypothesis → Result := by
  intro H D hD
  let v : Fin (D.card + 1) → ℝ :=
    Fin.cons (0 : ℝ) (fun j => ((D.equivFin.symm j : D) : ℝ))
  have hinj : Function.Injective v := by
    show Function.Injective
      (Fin.cons (0 : ℝ) (fun j => ((D.equivFin.symm j : D) : ℝ)) : Fin (D.card + 1) → ℝ)
    refine Fin.cons_injective_iff.2 ⟨?_, ?_⟩
    · rintro ⟨j, hj⟩
      have := hD _ (D.equivFin.symm j).2
      exact this.ne' hj
    · intro a b hab
      exact D.equivFin.symm.injective (Subtype.ext hab)
  obtain ⟨t, -, ht⟩ := H (D.card + 1) v hinj 0
  have hK : (0 : ℝ) < ((D.card + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have key : ∀ d ∈ D,
      1 / ((D.card + 1 : ℕ) : ℝ) ≤ ‖((t * d : ℝ) : UnitAddCircle)‖ := by
    intro d hd
    have h := ht (Fin.succ (D.equivFin ⟨d, hd⟩)) (Fin.succ_ne_zero _)
    have hv0 : v 0 = 0 := rfl
    have hvs : v (Fin.succ (D.equivFin ⟨d, hd⟩)) = d := by simp [v]
    rw [hv0, hvs, dist_comm, dist_eq_norm] at h
    have h0 : runnerPos 0 t = 0 := by
      first
        | simp [runnerPos]
        | (show ((t * 0 : ℝ) : UnitAddCircle) = 0
           rw [mul_zero]
           rfl)
    rw [h0, sub_zero] at h
    exact h
  have hlt : ∀ x : ℝ,
      ⌊((D.card + 1 : ℕ) : ℝ) * Int.fract (t * x)⌋₊ < D.card + 1 := by
    intro x
    rw [Nat.floor_lt (mul_nonneg hK.le (Int.fract_nonneg _))]
    calc ((D.card + 1 : ℕ) : ℝ) * Int.fract (t * x)
        < ((D.card + 1 : ℕ) : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hK
      _ = ((D.card + 1 : ℕ) : ℝ) := mul_one _
  refine ⟨fun x => ⟨_, hlt x⟩, ?_⟩
  intro x y hxy hc
  have hc' : ⌊((D.card + 1 : ℕ) : ℝ) * Int.fract (t * x)⌋₊
      = ⌊((D.card + 1 : ℕ) : ℝ) * Int.fract (t * y)⌋₊ := congrArg Fin.val hc
  have h1 := floor_close hK _ _ hc'
  have h2 := floor_close hK _ _ hc'.symm
  rcases abs_choice (x - y) with h | h
  · rw [h] at hxy
    have := key _ hxy
    rw [show t * x - t * y = t * (x - y) by ring] at h1
    linarith
  · rw [h] at hxy
    have := key _ hxy
    rw [show t * y - t * x = t * (-(x - y)) by ring] at h2
    linarith
