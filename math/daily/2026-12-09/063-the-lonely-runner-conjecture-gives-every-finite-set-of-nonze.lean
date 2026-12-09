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
/-- Every finite family of `n` nonzero distances on the real line admits a Borel measurable
proper coloring with `n + 1` colors: points at any of the given distances get distinct colors. -/
def Result : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ), (∀ i, d i ≠ 0) →
    ∃ c : ℝ → Fin (n + 1), Measurable c ∧ ∀ (x : ℝ) (i : Fin n), c (x + d i) ≠ c x

-- @@ Proof
lemma anti (h : Hypothesis) (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / ((n : ℝ) + 1) ≤ |t * d i - (round (t * d i) : ℝ)| := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, S = Finset.univ.image d := ⟨_, rfl⟩
  have h0 : (0 : ℝ) ∉ S := by
    intro hm
    rw [hS, Finset.mem_image] at hm
    obtain ⟨i, _, hi⟩ := hm
    exact hd i hi
  let w : Fin S.card → ℝ := fun j => (S.equivFin.symm j : ℝ)
  have hw : Function.Injective w := by
    intro a b hab
    exact S.equivFin.symm.injective (Subtype.ext hab)
  let v : Fin (S.card + 1) → ℝ := Fin.cons (0 : ℝ) w
  have hv : Function.Injective v := by
    refine Fin.cons_injective_iff.mpr ⟨?_, hw⟩
    rintro ⟨j, hj⟩
    have hm := (S.equivFin.symm j).2
    change w j ∈ S at hm
    rw [hj] at hm
    exact h0 hm
  obtain ⟨t, -, ht⟩ := h (S.card + 1) v hv 0
  refine ⟨t, fun i => ?_⟩
  have hmem : d i ∈ S := by
    rw [hS]; exact Finset.mem_image_of_mem d (Finset.mem_univ i)
  let j := S.equivFin ⟨d i, hmem⟩
  have hwj : w j = d i := by
    show ((S.equivFin.symm (S.equivFin ⟨d i, hmem⟩)) : ℝ) = d i
    rw [Equiv.symm_apply_apply]
  have key := ht j.succ (Fin.succ_ne_zero j)
  have hv0 : v 0 = 0 := by
    show (Fin.cons (0 : ℝ) w : Fin (S.card + 1) → ℝ) 0 = 0
    rw [Fin.cons_zero]
  have hvj : v j.succ = d i := by
    show (Fin.cons (0 : ℝ) w : Fin (S.card + 1) → ℝ) j.succ = d i
    rw [Fin.cons_succ]; exact hwj
  rw [hv0, hvj] at key
  have hcardn : S.card ≤ n := by
    rw [hS]
    exact Finset.card_image_le.trans (by simp)
  have hcard : ((S.card : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcardn
    linarith
  have hpos : (0 : ℝ) < ((S.card : ℕ) : ℝ) + 1 := by positivity
  have hz0 : ((t * 0 : ℝ) : UnitAddCircle) = 0 := by
    rw [mul_zero]
    rfl
  have e : dist (runnerPos 0 t) (runnerPos (d i) t)
      = |t * d i - (round (t * d i) : ℝ)| := by
    rw [dist_comm, dist_eq_norm]
    show ‖((t * d i : ℝ) : UnitAddCircle) - ((t * 0 : ℝ) : UnitAddCircle)‖ = _
    rw [hz0, sub_zero]
    rw [UnitAddCircle.norm_eq]
  have key' : (1 : ℝ) / ((S.card : ℝ) + 1) ≤ |t * d i - (round (t * d i) : ℝ)| := by
    have k2 := key
    rw [e] at k2
    push_cast at k2
    exact k2
  calc (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((S.card : ℝ) + 1) :=
        one_div_le_one_div_of_le hpos hcard
    _ ≤ _ := key'

theorem main : Hypothesis → Result := by
  intro h n d hd
  obtain ⟨t, ht⟩ := anti h n d hd
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let f : ℝ → ℕ := fun x => ⌊((n : ℝ) + 1) * Int.fract (t * x)⌋₊
  let g : ℕ → Fin (n + 1) := fun m => ⟨min m n, by omega⟩
  have hf_le : ∀ x, f x ≤ n := by
    intro x
    have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1) * Int.fract (t * x) :=
      mul_nonneg hN.le (Int.fract_nonneg _)
    have h1 : ((n : ℝ) + 1) * Int.fract (t * x) < (n : ℝ) + 1 := by
      have := Int.fract_lt_one (t * x)
      nlinarith
    have h1' : ((n : ℝ) + 1) * Int.fract (t * x) < ((n + 1 : ℕ) : ℝ) := by
      push_cast; exact h1
    have h2 : f x < n + 1 := (Nat.floor_lt h0).mpr h1'
    omega
  refine ⟨g ∘ f, ?_, ?_⟩
  · have hg : Measurable g := by
      first
        | exact measurable_of_countable g
        | exact measurable_from_nat
    have hf : Measurable f := by
      first
        | exact Nat.measurable_floor.comp
            ((measurable_fract.comp (measurable_const_mul t)).const_mul _)
        | fun_prop
        | measurability
    exact hg.comp hf
  · intro x i hc
    have hc' : f (x + d i) = f x := by
      have h3 := congrArg Fin.val hc
      change min (f (x + d i)) n = min (f x) n at h3
      have := hf_le (x + d i)
      have := hf_le x
      omega
    have hA0 : 0 ≤ ((n : ℝ) + 1) * Int.fract (t * (x + d i)) :=
      mul_nonneg hN.le (Int.fract_nonneg _)
    have hB0 : 0 ≤ ((n : ℝ) + 1) * Int.fract (t * x) :=
      mul_nonneg hN.le (Int.fract_nonneg _)
    have a1 := Nat.floor_le hA0
    have a2 := Nat.lt_floor_add_one (((n : ℝ) + 1) * Int.fract (t * (x + d i)))
    have b1 := Nat.floor_le hB0
    have b2 := Nat.lt_floor_add_one (((n : ℝ) + 1) * Int.fract (t * x))
    have hnat : ⌊((n : ℝ) + 1) * Int.fract (t * (x + d i))⌋₊
        = ⌊((n : ℝ) + 1) * Int.fract (t * x)⌋₊ := hc'
    have hc'' : (⌊((n : ℝ) + 1) * Int.fract (t * (x + d i))⌋₊ : ℝ)
        = (⌊((n : ℝ) + 1) * Int.fract (t * x)⌋₊ : ℝ) := by
      rw [hnat]
    have hz : |Int.fract (t * (x + d i)) - Int.fract (t * x)| < 1 / ((n : ℝ) + 1) := by
      rw [abs_sub_lt_iff]
      constructor
      · rw [lt_div_iff₀ hN]; nlinarith
      · rw [lt_div_iff₀ hN]; nlinarith
    have e1 : Int.fract (t * (x + d i)) - Int.fract (t * x)
        = t * d i - ((⌊t * (x + d i)⌋ - ⌊t * x⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    rw [e1] at hz
    have hr := round_le (t * d i) (⌊t * (x + d i)⌋ - ⌊t * x⌋)
    have hti := ht i
    linarith
