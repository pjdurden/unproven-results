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
lemma rank_zero_ac (r : Fin 0 → FreeGroup (Fin 0)) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have h : r = fun i => FreeGroup.of i := funext (fun i => i.elim0)
  subst h
  exact Relation.ReflTransGen.refl

lemma rank_one_power (w : FreeGroup (Fin 1)) :
    ∃ k : ℤ, FreeGroup.of (0 : Fin 1) ^ k = w := by
  have hrange : Set.range (FreeGroup.of : Fin 1 → FreeGroup (Fin 1)) = {FreeGroup.of 0} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Set.mem_singleton _
    · intro hx
      exact ⟨0, (Set.mem_singleton_iff.1 hx).symm⟩
  have htop : Subgroup.closure (Set.range (FreeGroup.of : Fin 1 → FreeGroup (Fin 1))) = ⊤ :=
    FreeGroup.closure_range_of _
  have hw : w ∈ Subgroup.closure ({FreeGroup.of (0 : Fin 1)} : Set (FreeGroup (Fin 1))) := by
    rw [← hrange, htop]
    exact Subgroup.mem_top w
  exact Subgroup.mem_closure_singleton.1 hw

lemma int_mul_eq_one {k m : ℤ} (h : k * m = 1) : k = 1 ∨ k = -1 := by
  first
    | exact Int.eq_one_or_neg_one_of_mul_eq_one h
    | exact Int.isUnit_iff.1 ⟨⟨k, m, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma rank_one_ac (r : Fin 1 → FreeGroup (Fin 1)) (hP : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  obtain ⟨k, hk⟩ := rank_one_power (r 0)
  let φ : FreeGroup (Fin 1) →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))
  have hφ : φ (FreeGroup.of 0) = Multiplicative.ofAdd (1 : ℤ) := by
    simp [φ]
  let N : Subgroup (FreeGroup (Fin 1)) := (Subgroup.zpowers (φ (r 0))).comap φ
  have hN : N.Normal := by
    first
      | exact Subgroup.Normal.comap inferInstance φ
      | exact inferInstance
  have hsub : Set.range r ⊆ N := by
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Subgroup.mem_comap.2 (Subgroup.mem_zpowers _)
  have hle : Subgroup.normalClosure (Set.range r) ≤ N :=
    Subgroup.normalClosure_le_normal hsub
  have hmem : FreeGroup.of (0 : Fin 1) ∈ N := by
    unfold PresentsTrivial at hP
    rw [hP] at hle
    exact hle (Subgroup.mem_top _)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 hmem)
  rw [← hk, map_zpow, ← zpow_mul, hφ] at hm
  have h2 : k * m = 1 := by
    have := congrArg Multiplicative.toAdd hm
    first
      | simpa [toAdd_zpow] using this
      | (simp at this; linarith)
  rcases int_mul_eq_one h2 with rfl | rfl
  · have hr : r = fun i => FreeGroup.of i := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      first
        | (rw [← hk, zpow_one])
        | simp [← hk]
    subst hr
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine Or.inl ⟨0, ?_⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    first
      | (rw [Function.update_self, ← hk, zpow_neg_one, inv_inv])
      | (rw [Function.update_same, ← hk, zpow_neg_one, inv_inv])
      | simp [← hk]

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hP, hN⟩
  match n, r, hP, hN with
  | 0, r, _, hN => exact absurd (rank_zero_ac r) hN
  | 1, r, hP, hN => exact absurd (rank_one_ac r hP) hN
  | n + 2, r, hP, hN => exact ⟨n + 2, by omega, r, hP, hN⟩
