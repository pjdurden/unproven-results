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
/-- Two lists of relators are AC-equivalent: they are linked by a finite chain of AC moves,
each applied in either direction. -/
def ACEquivalent {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  Relation.EqvGen ACStep r s

/-- Some balanced presentation of the trivial group lies in a different AC-equivalence class
from the standard presentation, even when moves may be used backwards. -/
def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ ACEquivalent r (fun i => FreeGroup.of i)

-- @@ Proof
theorem acStep_rev {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    Relation.ReflTransGen ACStep s r := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · refine Relation.ReflTransGen.single (Or.inl ⟨i, ?_⟩)
    funext k
    by_cases hki : k = i
    · subst hki
      simp [Function.update_apply]
    · simp [Function.update_apply, hki]
  · have h1 : ACStep (Function.update r i (r i * r j))
        (Function.update (Function.update r i (r i * r j)) j (r j)⁻¹) := by
      refine Or.inl ⟨j, ?_⟩
      funext k
      by_cases hki : k = i
      · subst hki
        simp [Function.update_apply, hij, hij.symm]
      · by_cases hkj : k = j
        · subst hkj
          simp [Function.update_apply, hij, hij.symm, hki]
        · simp [Function.update_apply, hki, hkj]
    have h2 : ACStep (Function.update (Function.update r i (r i * r j)) j (r j)⁻¹)
        (Function.update r j (r j)⁻¹) := by
      refine Or.inr (Or.inl ⟨i, j, hij, ?_⟩)
      funext k
      by_cases hki : k = i
      · subst hki
        simp [Function.update_apply, hij, hij.symm]
      · by_cases hkj : k = j
        · subst hkj
          simp [Function.update_apply, hij, hij.symm, hki]
        · simp [Function.update_apply, hki, hkj]
    have h3 : ACStep (Function.update r j (r j)⁻¹) r := by
      refine Or.inl ⟨j, ?_⟩
      funext k
      by_cases hkj : k = j
      · subst hkj
        simp [Function.update_apply]
      · simp [Function.update_apply, hkj]
    exact Relation.ReflTransGen.head h1
      (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.single h3))
  · refine Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨i, g⁻¹, ?_⟩)))
    funext k
    by_cases hki : k = i
    · subst hki
      simp [Function.update_apply, mul_assoc] <;> group
    · simp [Function.update_apply, hki]
  · refine Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨i, j, ?_⟩)))
    funext k
    simp [Function.comp_apply]

theorem rtg_symm {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep r s) : Relation.ReflTransGen ACStep s r := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (acStep_rev hbc).trans ih

theorem eqvGen_imp {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.EqvGen ACStep r s) : Relation.ReflTransGen ACStep r s := by
  induction h with
  | rel _ _ hab => exact Relation.ReflTransGen.single hab
  | refl _ => exact Relation.ReflTransGen.refl
  | symm _ _ _ ih => exact rtg_symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem rtg_imp_eqvGen {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep r s) : Relation.EqvGen ACStep r s := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  exact ⟨n, r, hr, fun h => hn (eqvGen_imp h)⟩

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, r, hr, hn⟩
  exact ⟨n, r, hr, fun h => hn (rtg_imp_eqvGen h)⟩
