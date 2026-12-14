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
/-- There is a balanced presentation of the trivial group with at least two generators
that cannot be reduced to the trivial presentation by Andrews–Curtis moves. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)

-- @@ Proof
theorem zpowers_of_zero_eq_top :
    Subgroup.zpowers (FreeGroup.of (0 : Fin 1)) = ⊤ := by
  rw [eq_top_iff, ← FreeGroup.closure_range_of (α := Fin 1), Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x 0]
  exact Subgroup.mem_zpowers _

theorem ac_zero (r : Fin 0 → FreeGroup (Fin 0)) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have hr : r = fun i => FreeGroup.of i := funext fun i => i.elim0
  subst hr
  exact Relation.ReflTransGen.refl

theorem int_mul_eq_one {m k : ℤ} (h1 : m * k = 1) : m = 1 ∨ m = -1 := by
  first
  | exact Int.eq_one_or_neg_one_of_mul_eq_one h1
  | exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one k h1)
  | exact Int.isUnit_iff.mp (isUnit_of_mul_eq_one m k h1)
  | (rcases le_or_gt m 0 with hm | hm <;> rcases le_or_gt k 0 with hk | hk <;>
      [right; (exfalso; nlinarith); (exfalso; nlinarith); left] <;> nlinarith)

theorem ac_one (r : Fin 1 → FreeGroup (Fin 1)) (htriv : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have hpow : ∀ g : FreeGroup (Fin 1), ∃ k : ℤ, FreeGroup.of (0 : Fin 1) ^ k = g := by
    intro g
    have hg : g ∈ Subgroup.zpowers (FreeGroup.of (0 : Fin 1)) := by
      rw [zpowers_of_zero_eq_top]; trivial
    exact Subgroup.mem_zpowers_iff.mp hg
  have hcomm : ∀ g h : FreeGroup (Fin 1), g * h = h * g := by
    intro g h
    obtain ⟨k, rfl⟩ := hpow g
    obtain ⟨l, rfl⟩ := hpow h
    rw [← zpow_add, ← zpow_add, add_comm]
  have hN : (Subgroup.zpowers (r 0)).Normal :=
    ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  have hle : Subgroup.normalClosure (Set.range r) ≤ Subgroup.zpowers (r 0) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact Subgroup.mem_zpowers _
  unfold PresentsTrivial at htriv
  rw [htriv] at hle
  obtain ⟨k, hk⟩ :=
    Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_top (FreeGroup.of (0 : Fin 1))))
  obtain ⟨m, hm⟩ := hpow (r 0)
  rw [← hm, ← zpow_mul] at hk
  have hφ := congrArg (FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))) hk
  have hφa : FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))
      (FreeGroup.of (0 : Fin 1)) = Multiplicative.ofAdd (1 : ℤ) := by simp
  rw [map_zpow, hφa] at hφ
  have h1 : m * k = 1 := by
    have h2 := congrArg Multiplicative.toAdd hφ
    simpa using h2
  rcases int_mul_eq_one h1 with h | h
  · have hr : r = fun i => FreeGroup.of i := by
      funext i
      rw [Subsingleton.elim i 0, ← hm, h, zpow_one]
    subst hr
    exact Relation.ReflTransGen.refl
  · have h0 : r 0 = (FreeGroup.of (0 : Fin 1))⁻¹ := by
      rw [← hm, h, zpow_neg, zpow_one]
    refine Relation.ReflTransGen.single (Or.inl ⟨0, ?_⟩)
    funext i
    rw [Subsingleton.elim i 0]
    simp [h0]

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hnot⟩
  refine ⟨n, ?_, r, hr, hnot⟩
  by_contra hlt
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact hnot (ac_zero r)
  · exact hnot (ac_one r hr)

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, -, r, hr, hnot⟩
  exact ⟨n, r, hr, hnot⟩
