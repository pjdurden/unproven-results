-- @@ Hyp
/-- One Andrews–Curtis move on a list of `n` relators in the free group on `n` generators:
invert a relator, multiply one relator by a different one, conjugate a relator by any
element of the free group, or swap two relators. (Swaps already follow from the other moves,
so including them does not change which presentations are reachable.) -/
def ACStep {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  (∃ i, s = Function.update r i (r i)⁻¹) ∨
  (∃ i j, i ≠ j ∧ s = Function.update r i (r i * r j)) ∨
  (∃ i, ∃ g : FreeGroup (Fin n), s = Function.update r i (g * r i * g⁻¹)) ∨
  (∃ i j, s = r ∘ Equiv.swap i j)

/-- The relators `r` present the trivial group: their normal closure is the whole free group. -/
def PresentsTrivial {n : ℕ} (r : Fin n → FreeGroup (Fin n)) : Prop :=
  Subgroup.normalClosure (Set.range r) = ⊤

/-- The Andrews–Curtis conjecture fails: for some `n`, there is a balanced presentation of the
trivial group (`n` generators, `n` relators) that no finite sequence of AC moves turns into
the trivial presentation `⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩`. -/
def Hypothesis : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)

-- @@ Stmt
/-- Exponent sum homomorphism: every generator goes to `1 ∈ ℤ` (written multiplicatively). -/
def expSumHom (n : ℕ) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

/-- The exponent sum of a word: the total of all its generator exponents. -/
def expSum {n : ℕ} (w : FreeGroup (Fin n)) : ℤ := Multiplicative.toAdd (expSumHom n w)

/-- In some rank `n ≥ 2` there are Andrews–Curtis counterexamples whose `i`-th relator has
arbitrarily large exponent sum in absolute value. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ i : Fin n, ∀ N : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) ∧
    (N : ℤ) ≤ |expSum (r i)|

-- @@ Proof
theorem expSum_mul {n : ℕ} (a b : FreeGroup (Fin n)) :
    expSum (a * b) = expSum a + expSum b := by
  simp [expSum]

theorem expSum_pow {n : ℕ} (a : FreeGroup (Fin n)) (k : ℕ) :
    expSum (a ^ k) = (k : ℤ) * expSum a := by
  simp [expSum, nsmul_eq_mul]

theorem expSum_of {n : ℕ} (i : Fin n) : expSum (FreeGroup.of i) = 1 := by
  simp [expSum, expSumHom]

theorem exists_expSum_ne {n : ℕ} (hn : 0 < n) (r : Fin n → FreeGroup (Fin n))
    (h : PresentsTrivial r) : ∃ j, expSum (r j) ≠ 0 := by
  by_contra hc
  push_neg at hc
  have hle : Subgroup.normalClosure (Set.range r) ≤ (expSumHom n).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simpa [expSum] using hc j
  unfold PresentsTrivial at h
  rw [h] at hle
  have hmem : FreeGroup.of (⟨0, hn⟩ : Fin n) ∈ (expSumHom n).ker := hle (Subgroup.mem_top _)
  rw [MonoidHom.mem_ker] at hmem
  have h1 := expSum_of (n := n) ⟨0, hn⟩
  rw [expSum, hmem] at h1
  simp at h1

theorem rank_one {r : Fin 1 → FreeGroup (Fin 1)} (h : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have hcomp : (zpowersHom (FreeGroup (Fin 1)) (FreeGroup.of 0)).comp (expSumHom 1)
      = MonoidHom.id _ := by
    ext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp [expSumHom]
  have hrep : ∀ w : FreeGroup (Fin 1), w = FreeGroup.of 0 ^ expSum w := by
    intro w
    have := DFunLike.congr_fun hcomp w
    simpa [expSum] using this.symm
  have hx : FreeGroup.of (0 : Fin 1) ∈ Subgroup.normalClosure (Set.range r) := by
    unfold PresentsTrivial at h
    rw [h]; exact Subgroup.mem_top _
  have hle : Subgroup.normalClosure (Set.range r) ≤
      (Subgroup.zpowers (Multiplicative.ofAdd (expSum (r 0)))).comap (expSumHom 1) := by
    have : ((Subgroup.zpowers (Multiplicative.ofAdd (expSum (r 0)))).comap
        (expSumHom 1)).Normal := Subgroup.Normal.comap inferInstance _
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have he : expSumHom 1 (r 0) = Multiplicative.ofAdd (expSum (r 0)) := by simp [expSum]
    rw [SetLike.mem_coe, Subgroup.mem_comap, he]
    exact Subgroup.mem_zpowers _
  have hx' := hle hx
  rw [Subgroup.mem_comap, Subgroup.mem_zpowers_iff] at hx'
  obtain ⟨m, hm⟩ := hx'
  have h2 : m * expSum (r 0) = 1 := by
    have h3 := congrArg Multiplicative.toAdd hm
    have h4 : Multiplicative.toAdd (expSumHom 1 (FreeGroup.of 0)) = 1 := expSum_of 0
    rw [h4, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h3
    exact h3
  have hcases : expSum (r 0) = 1 ∨ expSum (r 0) = -1 := by
    first
      | exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h2)
      | exact Int.isUnit_iff.mp (isUnit_of_mul_eq_one _ m (by rw [mul_comm]; exact h2))
  rcases hcases with he1 | he1
  · have h0 := hrep (r 0)
    rw [he1, zpow_one] at h0
    have hr : r = fun i => FreeGroup.of i := by
      funext i
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact h0
    rw [hr]
  · have h0 := hrep (r 0)
    rw [he1, zpow_neg_one] at h0
    apply Relation.ReflTransGen.single
    left
    refine ⟨0, ?_⟩
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp [h0]

theorem step_reach {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (hij : i ≠ j) :
    ∀ k : ℕ, Relation.ReflTransGen ACStep r (Function.update r i (r i * r j ^ k)) := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, mul_one, Function.update_eq_self]
  | succ k ih =>
    refine Relation.ReflTransGen.tail ih ?_
    refine Or.inr (Or.inl ⟨i, j, hij, ?_⟩)
    funext x
    by_cases hx : x = i
    · rw [hx]
      simp [hij.symm, pow_succ, mul_assoc]
    · simp [Function.update_apply, hx]

theorem presents_update {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (k : ℕ) (h : PresentsTrivial r) :
    PresentsTrivial (Function.update r i (r i * r j ^ k)) := by
  unfold PresentsTrivial at *
  have hmem : ∀ t, Function.update r i (r i * r j ^ k) t ∈
      Subgroup.normalClosure (Set.range (Function.update r i (r i * r j ^ k))) :=
    fun t => Subgroup.subset_normalClosure ⟨t, rfl⟩
  have hsi : Function.update r i (r i * r j ^ k) i = r i * r j ^ k := by simp
  have hsj : Function.update r i (r i * r j ^ k) j = r j := by
    simp [hij.symm]
  apply eq_top_iff.mpr
  rw [← h]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨m, rfl⟩
  by_cases hm : m = i
  · subst hm
    have hx := Subgroup.mul_mem _ (hmem m) (Subgroup.inv_mem _ (Subgroup.pow_mem _ (hmem j) k))
    rw [hsi, hsj, mul_inv_cancel_right] at hx
    exact hx
  · have hx := hmem m
    rw [Function.update_of_ne hm] at hx
    exact hx

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hP, hN⟩
  have hn2 : 2 ≤ n := by
    rcases n with _ | _ | n
    · exfalso
      apply hN
      have hr : r = fun i => FreeGroup.of i := funext (fun i => i.elim0)
      rw [hr]
    · exact absurd (rank_one hP) hN
    · omega
  obtain ⟨j, hj⟩ := exists_expSum_ne (by omega) r hP
  have hex : ∃ i : Fin n, i ≠ j := by
    by_cases h0 : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [← h] at h0; simp at h0⟩
  obtain ⟨i, hij⟩ := hex
  refine ⟨n, hn2, i, fun N => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = N + |expSum (r i)| :=
    ⟨N + (expSum (r i)).natAbs, by simp⟩
  refine ⟨Function.update r i (r i * r j ^ k), presents_update r i j hij k hP,
    fun hs => hN ((step_reach r i j hij k).trans hs), ?_⟩
  have hval : expSum (Function.update r i (r i * r j ^ k) i)
      = expSum (r i) + (k : ℤ) * expSum (r j) := by
    simp [expSum_mul, expSum_pow]
  rw [hval]
  have ha1 := le_abs_self (expSum (r i))
  have ha2 := neg_abs_le (expSum (r i))
  have hk0 : (0 : ℤ) ≤ k := by positivity
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · have hb : expSum (r j) ≤ -1 := by omega
    have h5 : (k : ℤ) * expSum (r j) ≤ -k := by nlinarith
    have hc := neg_abs_le (expSum (r i) + (k : ℤ) * expSum (r j))
    linarith
  · have hb : 1 ≤ expSum (r j) := by omega
    have h5 : (k : ℤ) ≤ k * expSum (r j) := by nlinarith
    have hc := le_abs_self (expSum (r i) + (k : ℤ) * expSum (r j))
    linarith

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, _, i, h⟩
  obtain ⟨r, hP, hN, _⟩ := h 0
  exact ⟨n, r, hP, hN⟩
