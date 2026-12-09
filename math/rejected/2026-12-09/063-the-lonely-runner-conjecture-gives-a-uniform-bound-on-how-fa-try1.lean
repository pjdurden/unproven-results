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
/-- Simultaneous anti-approximation: for any `n` reals there is one dilation `t` such that
every nonzero `t * v i` lies at distance at least `1/(n+1)` from the nearest integer. -/
def Result : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ), ∃ t : ℝ, ∀ i : Fin n, v i ≠ 0 →
    (1 : ℝ) / ((n : ℝ) + 1) ≤ |t * v i - (round (t * v i) : ℝ)|

-- @@ Proof
lemma dist_runner_zero (t x : ℝ) :
    dist (runnerPos 0 t) (runnerPos x t) = |t * x - (round (t * x) : ℝ)| := by
  have h1 : runnerPos 0 t = 0 := by
    unfold runnerPos
    rw [mul_zero]
    first
      | rfl
      | simp
      | exact QuotientAddGroup.mk_zero _
  rw [h1, dist_comm, dist_zero_right]
  unfold runnerPos
  first
    | (rw [AddCircle.norm_eq]; simp)
    | simp [AddCircle.norm_eq]

theorem main : Hypothesis → Result := by
  intro H n v
  classical
  set S : Finset ℝ := insert 0 (Finset.univ.image v) with hS
  have h0 : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hv : ∀ i, v i ∈ S := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ i))
  let e : Fin S.card ≃ S := S.equivFin.symm
  let w : Fin S.card → ℝ := fun j => ((e j : S) : ℝ)
  have hw : Function.Injective w := by
    intro a b hab
    exact e.injective (Subtype.ext hab)
  obtain ⟨t, -, ht⟩ := H S.card w hw (e.symm ⟨0, h0⟩)
  refine ⟨t, fun i hi => ?_⟩
  have hne : e.symm ⟨v i, hv i⟩ ≠ e.symm ⟨0, h0⟩ := by
    intro h
    exact hi (congrArg Subtype.val (e.symm.injective h))
  have key := ht _ hne
  have hw0 : w (e.symm ⟨0, h0⟩) = 0 := by
    first
      | simp only [w, Equiv.apply_symm_apply]
      | simp [w]
  have hwi : w (e.symm ⟨v i, hv i⟩) = v i := by
    first
      | simp only [w, Equiv.apply_symm_apply]
      | simp [w]
  rw [hw0, hwi, dist_runner_zero] at key
  have hcard : S.card ≤ n + 1 := by
    calc S.card ≤ (Finset.univ.image v).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = n + 1 := by simp
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hp : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
  have hc : (S.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcard
  exact le_trans (one_div_le_one_div_of_le hp hc) key
