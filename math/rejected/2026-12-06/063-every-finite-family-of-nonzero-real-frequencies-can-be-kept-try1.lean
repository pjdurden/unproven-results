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
/-- Distance from a real number to the nearest integer. -/
def distToInt (x : ℝ) : ℝ := |x - round x|

/-- For any finite family of nonzero real numbers `d i` (repeats and signs allowed), some
single real `t` puts every `t * d i` at distance at least `1 / (n + 1)` from the integers,
where `n` is the size of the family. -/
def Result : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℝ), (∀ i, d i ≠ 0) →
    ∃ t : ℝ, ∀ i, 1 / ((Fintype.card ι : ℝ) + 1) ≤ distToInt (t * d i)

-- @@ Proof
lemma distToInt_eq_norm (x : ℝ) : distToInt x = ‖(x : UnitAddCircle)‖ := by
  first
    | (rw [AddCircle.norm_eq]; simp [distToInt])
    | simp [distToInt, AddCircle.norm_eq]

lemma distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  rw [distToInt_eq_norm, distToInt_eq_norm]
  first
    | simp
    | rw [AddCircle.coe_neg, norm_neg]

lemma distToInt_mul_abs (t d : ℝ) : distToInt (t * d) = distToInt (t * |d|) := by
  rcases abs_choice d with h | h
  · rw [h]
  · rw [h, mul_neg, distToInt_neg]

lemma dist_runnerPos_zero (s t : ℝ) :
    dist (runnerPos 0 t) (runnerPos s t) = distToInt (t * s) := by
  rw [distToInt_eq_norm, dist_comm, dist_eq_norm]
  simp [runnerPos]

theorem main : Hypothesis → Result := by
  intro H ι hι d hd
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, S = Finset.univ.image (fun i => |d i|) := ⟨_, rfl⟩
  have hSpos : ∀ x ∈ S, 0 < x := by
    rw [hS]
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    rw [← hi]
    exact abs_pos.mpr (hd i)
  have hcard : S.card ≤ Fintype.card ι := by
    rw [hS]
    exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  have hpos : ∀ j : Fin S.card, 0 < S.orderEmbOfFin rfl j :=
    fun j => hSpos _ (Finset.orderEmbOfFin_mem S rfl j)
  have hinj : Function.Injective
      (Fin.cons (0 : ℝ) (fun j : Fin S.card => S.orderEmbOfFin rfl j) :
        Fin (S.card + 1) → ℝ) := by
    apply Fin.cons_injective_iff.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj⟩
      exact (hpos j).ne' hj
    · intro a b hab
      exact (S.orderEmbOfFin rfl).injective hab
  obtain ⟨t, -, ht⟩ := H (S.card + 1) _ hinj 0
  refine ⟨t, fun i => ?_⟩
  have hmem : |d i| ∈ S := by
    rw [hS]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hrange : |d i| ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hmem
  obtain ⟨j, hj⟩ := hrange
  have habs := distToInt_mul_abs t (d i)
  have h1 := ht j.succ (Fin.succ_ne_zero j)
  simp only [Fin.cons_zero, Fin.cons_succ] at h1
  rw [dist_runnerPos_zero, hj, ← habs] at h1
  have hcard' : (S.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  calc 1 / ((Fintype.card ι : ℝ) + 1)
      ≤ 1 / ((S.card : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = 1 / ((S.card + 1 : ℕ) : ℝ) := by norm_num
    _ ≤ distToInt (t * d i) := h1
