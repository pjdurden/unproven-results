-- @@ Hyp
/-- The set of positive ordinates `γ > 0` of the nontrivial zeros of the Riemann zeta
function, meaning zeros `s` in the critical strip `0 < Re s < 1`. Each ordinate is
counted once, as an element of a set. -/
def zetaZeroOrdinates : Set ℝ :=
  {γ : ℝ | 0 < γ ∧ ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ s.im = γ ∧ riemannZeta s = 0}

/-- Linear independence conjecture: the positive ordinates of the nontrivial zeros
of the Riemann zeta function are linearly independent over `ℚ`. -/
def Hypothesis : Prop :=
  LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ))

-- @@ Stmt
/-- For two distinct positive zeta zero ordinates, one can choose `t` so that
`e^{i t γ} = 1` exactly while `e^{i t γ'}` is within `ε` of any prescribed phase `e^{iθ}`. -/
def Result : Prop :=
  ∀ γ γ' : ℝ, γ ∈ zetaZeroOrdinates → γ' ∈ zetaZeroOrdinates → γ ≠ γ' →
    ∀ θ ε : ℝ, 0 < ε →
      ∃ t : ℝ, ∃ k m : ℤ, t * γ = 2 * Real.pi * k ∧
        |t * γ' - θ - 2 * Real.pi * m| < ε

-- @@ Proof
theorem ratio_irrational (hH : Hypothesis) (A B : zetaZeroOrdinates) (hAB : A ≠ B) :
    Irrational ((B : ℝ) / (A : ℝ)) := by
  classical
  have hH' : LinearIndependent ℚ (fun γ : zetaZeroOrdinates => (γ : ℝ)) := hH
  have ha0 : (A : ℝ) ≠ 0 := by
    obtain ⟨hpos, -⟩ := A.2
    exact ne_of_gt hpos
  unfold Irrational
  rintro ⟨q, hq⟩
  have hq' : (q : ℝ) = (B : ℝ) / (A : ℝ) := hq
  have hs : ∀ (r : ℚ) (x : ℝ), r • x = (r : ℝ) * x := fun r x => by
    first
      | exact Rat.smul_def r x
      | simp [Rat.smul_def]
  have h1 : (if A = A then q else (-1 : ℚ)) = q := ite_eq_left_iff.mpr (fun h => absurd rfl h)
  have h2 : (if B = A then q else (-1 : ℚ)) = -1 := ite_eq_right_iff.mpr (fun h => absurd h hAB.symm)
  have key := linearIndependent_iff'.mp hH' {A, B}
    (fun i => if i = A then q else -1) ?_ B (by simp)
  · simp only [h2] at key
    norm_num at key
  · rw [Finset.sum_pair hAB]
    show (if A = A then q else (-1 : ℚ)) • (A : ℝ)
        + (if B = A then q else (-1 : ℚ)) • (B : ℝ) = 0
    rw [h1, h2, hs, hs, hq']
    have hc : (B : ℝ) / (A : ℝ) * (A : ℝ) = (B : ℝ) := by field_simp
    rw [hc]
    push_cast
    ring

theorem main : Hypothesis → Result := by
  intro hH γ γ' hγ hγ' hne θ ε hε
  have hirr0 : Irrational (γ' / γ) :=
    ratio_irrational hH ⟨γ, hγ⟩ ⟨γ', hγ'⟩ (fun h => hne (congrArg Subtype.val h))
  have hγ0 : γ ≠ 0 := by
    obtain ⟨hpos, -⟩ := hγ
    exact ne_of_gt hpos
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = γ' / γ := ⟨_, rfl⟩
  have hirr : Irrational α := by rw [hα]; exact hirr0
  have hd := (dense_addSubgroupClosure_pair_iff (a := α) (b := 1)).mpr (by simpa using hirr)
  let S : AddSubgroup ℝ :=
    { carrier := {x | ∃ k m : ℤ, x = k * α + m}
      add_mem' := by
        rintro x y ⟨k1, m1, rfl⟩ ⟨k2, m2, rfl⟩
        exact ⟨k1 + k2, m1 + m2, by push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro x ⟨k, m, rfl⟩
        exact ⟨-k, -m, by push_cast; ring⟩ }
  have hsub : AddSubgroup.closure ({α, 1} : Set ℝ) ≤ S := by
    rw [AddSubgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · show ∃ k m : ℤ, x = k * x + m
      exact ⟨1, 0, by simp⟩
    · show ∃ k m : ℤ, (1 : ℝ) = k * α + m
      exact ⟨0, 1, by simp⟩
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpos : 0 < ε / (2 * Real.pi) := by positivity
  obtain ⟨x, hxball, hxS⟩ := Metric.dense_iff.mp hd (θ / (2 * Real.pi)) _ hpos
  obtain ⟨k, m, hx⟩ : ∃ k m : ℤ, x = k * α + m := hsub hxS
  rw [Metric.mem_ball, Real.dist_eq] at hxball
  refine ⟨2 * Real.pi * k / γ, k, -m, ?_, ?_⟩
  · field_simp
  · have h2 : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    have e : 2 * Real.pi * k / γ * γ' - θ - 2 * Real.pi * ((-m : ℤ) : ℝ)
        = 2 * Real.pi * (x - θ / (2 * Real.pi)) := by
      rw [mul_sub, h2, hx, hα]
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc 2 * Real.pi * |x - θ / (2 * Real.pi)|
        < 2 * Real.pi * (ε / (2 * Real.pi)) := by gcongr
      _ = ε := by field_simp
