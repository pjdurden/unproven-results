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
/-- For every finite set `D` of positive reals (with `n = D.card` elements) there is a cell
length `L > 0` and a colouring `f` of the integers by `n + 1` colours such that, painting the
cell `[m L, (m+1) L)` of the real line with colour `f m`, no two points at a distance lying in
`D` receive the same colour. -/
def Result : Prop :=
  ∀ D : Finset ℝ, (∀ d ∈ D, 0 < d) →
    ∃ L : ℝ, 0 < L ∧ ∃ f : ℤ → Fin (D.card + 1),
      ∀ x : ℝ, ∀ d ∈ D, f ⌊x / L⌋ ≠ f ⌊(x + d) / L⌋

-- @@ Proof
/-- Speeds: a stationary runner followed by the elements of `D`. -/
def speeds (D : Finset ℝ) : Fin (D.card + 1) → ℝ :=
  Fin.cons (0 : ℝ) (fun j : Fin D.card => (D.equivFin.symm j).1)

lemma speeds_zero (D : Finset ℝ) : speeds D 0 = 0 := by
  simp only [speeds, Fin.cons_zero]

lemma speeds_succ (D : Finset ℝ) (j : Fin D.card) :
    speeds D j.succ = (D.equivFin.symm j).1 := by
  simp only [speeds, Fin.cons_succ]

lemma speeds_injective (D : Finset ℝ) (hpos : ∀ d ∈ D, 0 < d) :
    Function.Injective (speeds D) := by
  intro a b hab
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
  · rfl
  · rw [speeds_zero, speeds_succ] at hab
    exact absurd hab (hpos _ (D.equivFin.symm b).2).ne
  · rw [speeds_zero, speeds_succ] at hab
    exact absurd hab (hpos _ (D.equivFin.symm a).2).ne'
  · rw [speeds_succ, speeds_succ] at hab
    have h : D.equivFin.symm a = D.equivFin.symm b := Subtype.ext hab
    exact congrArg Fin.succ (D.equivFin.symm.injective h)

lemma dist_runner (s t : ℝ) :
    dist (runnerPos 0 t) (runnerPos s t) = |t * s - round (t * s)| := by
  unfold runnerPos
  rw [mul_zero, dist_comm, dist_eq_norm, ← AddCircle.coe_sub, sub_zero, AddCircle.norm_eq]
  simp

/-- Cyclic colouring of the integers by residues mod `n + 1`. -/
def cyc (n : ℕ) (m : ℤ) : Fin (n + 1) :=
  ⟨(m % ((n : ℤ) + 1)).toNat, by
    have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < (n : ℤ) + 1 by omega)
    have h2 := Int.emod_nonneg m (show (n : ℤ) + 1 ≠ 0 by omega)
    generalize m % ((n : ℤ) + 1) = r at h1 h2 ⊢
    omega⟩

lemma cyc_eq {n : ℕ} {a b : ℤ} (h : cyc n a = cyc n b) : ((n : ℤ) + 1) ∣ b - a := by
  have h' : (a % ((n : ℤ) + 1)).toNat = (b % ((n : ℤ) + 1)).toNat := congrArg Fin.val h
  have h1 := Int.emod_nonneg a (show (n : ℤ) + 1 ≠ 0 by omega)
  have h2 := Int.emod_nonneg b (show (n : ℤ) + 1 ≠ 0 by omega)
  have h3 : a % ((n : ℤ) + 1) = b % ((n : ℤ) + 1) := by
    generalize a % ((n : ℤ) + 1) = r1 at h' h1 ⊢
    generalize b % ((n : ℤ) + 1) = r2 at h' h2 ⊢
    omega
  exact Int.ModEq.dvd h3

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro D hpos
  by_cases hD : D.Nonempty
  swap
  · refine ⟨1, one_pos, fun _ => 0, ?_⟩
    intro x d hd
    exact absurd ⟨d, hd⟩ hD
  obtain ⟨t, ht0, ht⟩ := hyp (D.card + 1) (speeds D) (speeds_injective D hpos) 0
  have hCpos : (0 : ℝ) < (D.card : ℝ) + 1 := by positivity
  have key : ∀ d ∈ D, 1 / ((D.card : ℝ) + 1) ≤ |t * d - round (t * d)| := by
    intro d hd
    have h := ht (D.equivFin ⟨d, hd⟩).succ (Fin.succ_ne_zero _)
    rw [speeds_zero, speeds_succ, Equiv.symm_apply_apply, dist_runner, Nat.cast_add_one] at h
    exact h
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht0 with h | h
    · exact h
    · exfalso
      obtain ⟨d0, hd0⟩ := hD
      have h1 := key d0 hd0
      rw [← h, zero_mul, round_zero, Int.cast_zero, sub_zero, abs_zero] at h1
      have h2 : (0 : ℝ) < 1 / ((D.card : ℝ) + 1) := by positivity
      linarith
  refine ⟨1 / (((D.card : ℝ) + 1) * t), div_pos one_pos (mul_pos hCpos htpos), cyc D.card, ?_⟩
  intro x d hd heq
  have hx : x / (1 / (((D.card : ℝ) + 1) * t)) = ((D.card : ℝ) + 1) * t * x := by
    rw [div_div_eq_mul_div, div_one]; ring
  have hxd : (x + d) / (1 / (((D.card : ℝ) + 1) * t)) =
      ((D.card : ℝ) + 1) * t * x + ((D.card : ℝ) + 1) * t * d := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [hx, hxd] at heq
  obtain ⟨q, hq⟩ := cyc_eq heq
  have e1 := Int.floor_le (((D.card : ℝ) + 1) * t * x)
  have e2 := Int.lt_floor_add_one (((D.card : ℝ) + 1) * t * x)
  have e3 := Int.floor_le (((D.card : ℝ) + 1) * t * x + ((D.card : ℝ) + 1) * t * d)
  have e4 := Int.lt_floor_add_one (((D.card : ℝ) + 1) * t * x + ((D.card : ℝ) + 1) * t * d)
  have hq' := congrArg (fun z : ℤ => (z : ℝ)) hq
  push_cast at hq'
  have hlt : |t * d - q| < 1 / ((D.card : ℝ) + 1) := by
    rw [abs_sub_lt_iff, lt_div_iff₀ hCpos, lt_div_iff₀ hCpos]
    constructor <;> nlinarith
  linarith [key d hd, round_le (t * d) q]
