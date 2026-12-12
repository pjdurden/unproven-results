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
/-- One step of AC-equivalence: an AC move applied forwards or backwards. -/
def ACEquivStep {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  ACStep r s ∨ ACStep s r

/-- Some balanced presentation of the trivial group is not connected to the trivial
presentation by any chain of AC moves, each applied in either direction. -/
def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧
      ¬ Relation.ReflTransGen ACEquivStep (fun i => FreeGroup.of i) r

-- @@ Proof
theorem acStep_symm {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    Relation.ReflTransGen ACStep s r := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · apply Relation.ReflTransGen.single
    refine Or.inl ⟨i, ?_⟩
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update_apply, hk]
  · have hji : j ≠ i := fun h => hij h.symm
    let s := Function.update r i (r i * r j)
    let t1 := Function.update s j (s j)⁻¹
    let t2 := Function.update t1 i (t1 i * t1 j)
    have h1 : ACStep s t1 := Or.inl ⟨j, rfl⟩
    have h2 : ACStep t1 t2 := Or.inr (Or.inl ⟨i, j, hij, rfl⟩)
    have h3 : ACStep t2 (Function.update t2 j (t2 j)⁻¹) := Or.inl ⟨j, rfl⟩
    have heq : Function.update t2 j (t2 j)⁻¹ = r := by
      funext k
      simp only [t2, t1, s, Function.update_apply]
      split_ifs <;> simp_all [mul_assoc]
    rw [heq] at h3
    exact Relation.ReflTransGen.head h1
      (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.single h3))
  · apply Relation.ReflTransGen.single
    refine Or.inr (Or.inr (Or.inl ⟨i, g⁻¹, ?_⟩))
    funext k
    by_cases hk : k = i
    · subst hk
      simp [mul_assoc]
    · simp [Function.update_apply, hk]
  · apply Relation.ReflTransGen.single
    refine Or.inr (Or.inr (Or.inr ⟨i, j, ?_⟩))
    funext k
    simp [Function.comp_apply, Equiv.swap_apply_self]

theorem rtg_symm {n : ℕ} {a b : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep a b) : Relation.ReflTransGen ACStep b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.trans (acStep_symm hbc) ih

theorem sym_to_rtg {n : ℕ} {a b : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACEquivStep a b) : Relation.ReflTransGen ACStep a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with h | h
    · exact Relation.ReflTransGen.tail ih h
    · exact Relation.ReflTransGen.trans ih (acStep_symm h)

theorem rtg_to_sym {n : ℕ} {a b : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep a b) : Relation.ReflTransGen ACEquivStep a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Or.inl hbc)

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  exact ⟨n, r, hr, fun h => hn (rtg_symm (sym_to_rtg h))⟩

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, r, hr, hn⟩
  exact ⟨n, r, hr, fun h => hn (rtg_to_sym (rtg_symm h))⟩
