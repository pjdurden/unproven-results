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
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)

-- @@ Proof
lemma fg1_zpow (x : FreeGroup (Fin 1)) : ∃ k : ℤ, FreeGroup.of 0 ^ k = x := by
  have h1 : Set.range (FreeGroup.of : Fin 1 → FreeGroup (Fin 1)) = {FreeGroup.of 0} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0]
    · rintro rfl
      exact ⟨0, rfl⟩
  have hx : x ∈ Subgroup.zpowers (FreeGroup.of (0 : Fin 1)) := by
    rw [Subgroup.zpowers_eq_closure, ← h1, FreeGroup.closure_range_of]
    exact Subgroup.mem_top x
  exact Subgroup.mem_zpowers_iff.mp hx

lemma of0_zpow_eq_one {j : ℤ} (h : FreeGroup.of (0 : Fin 1) ^ j = 1) : j = 0 := by
  have := congrArg (fun g => Multiplicative.toAdd
    (FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) g)) h
  simpa using this

lemma rank_one_generator (r : Fin 1 → FreeGroup (Fin 1)) (h : PresentsTrivial r) :
    r 0 = FreeGroup.of 0 ∨ r 0 = (FreeGroup.of 0)⁻¹ := by
  obtain ⟨k, hk⟩ := fg1_zpow (r 0)
  have hcomm : ∀ a b : FreeGroup (Fin 1), a * b = b * a := by
    intro a b
    obtain ⟨p, rfl⟩ := fg1_zpow a
    obtain ⟨q, rfl⟩ := fg1_zpow b
    rw [← zpow_add, ← zpow_add, add_comm]
  have hN : (Subgroup.zpowers (r 0)).Normal :=
    ⟨fun n hn g => by rw [hcomm g n, mul_inv_cancel_right]; exact hn⟩
  have hle : Subgroup.normalClosure (Set.range r) ≤ Subgroup.zpowers (r 0) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact Subgroup.mem_zpowers _
  have h' : Subgroup.normalClosure (Set.range r) = ⊤ := h
  have hmem : FreeGroup.of (0 : Fin 1) ∈ Subgroup.zpowers (r 0) :=
    hle (by rw [h']; exact Subgroup.mem_top _)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  rw [← hk, ← zpow_mul] at hm
  have h1 : FreeGroup.of (0 : Fin 1) ^ (k * m - 1) = 1 := by
    rw [zpow_sub, hm, zpow_one, mul_inv_cancel]
  have h2 := of0_zpow_eq_one h1
  have h3 : k * m = 1 := by omega
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h4 | h4
  · left
    rw [← hk, h4, zpow_one]
  · right
    rw [← hk, h4, zpow_neg, zpow_one]

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  refine ⟨n, ?_, r, hr, hn⟩
  by_contra hlt
  push_neg at hlt
  interval_cases n
  · apply hn
    have : r = fun i => FreeGroup.of i := funext (fun i => Fin.elim0 i)
    subst this
    exact Relation.ReflTransGen.refl
  · apply hn
    rcases rank_one_generator r hr with h | h
    · have : r = fun i => FreeGroup.of i := by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        exact h
      subst this
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      unfold ACStep
      refine Or.inl ⟨0, ?_⟩
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [h]

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, _, r, hr, hn⟩
  exact ⟨n, r, hr, hn⟩
