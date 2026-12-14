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
/-- Tuples reachable from the standard basis by Andrews–Curtis moves. -/
def ACOrbit (n : ℕ) : Set (Fin n → FreeGroup (Fin n)) :=
  {r | Relation.ReflTransGen ACStep (fun i => FreeGroup.of i) r}

/-- For some `n`, the AC orbit of the standard basis is a proper subset of the
normally generating `n`-tuples of `F_n`. -/
def Result : Prop :=
  ∃ n : ℕ, ACOrbit n ⊆ {r | PresentsTrivial r} ∧
    ∃ r, PresentsTrivial r ∧ r ∉ ACOrbit n

-- @@ Proof
theorem acStep_reverse {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    Relation.ReflTransGen ACStep s r := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · refine .single (Or.inl ⟨i, ?_⟩)
    funext k
    by_cases hki : k = i
    · subst hki
      simp [Function.update_apply]
    · simp [Function.update_apply, hki]
  · have hji : j ≠ i := Ne.symm hij
    refine .head (b := Function.update (Function.update r i (r i * r j)) j
        ((Function.update r i (r i * r j)) j)⁻¹) (Or.inl ⟨j, rfl⟩) ?_
    refine .head (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)) ?_
    refine .single (Or.inl ⟨j, ?_⟩)
    funext k
    by_cases hki : k = i
    · subst hki
      simp [Function.update_apply, hij, hji]
    · by_cases hkj : k = j
      · subst hkj
        simp [Function.update_apply, hij, hji]
      · simp [Function.update_apply, hki, hkj]
  · refine .single (Or.inr (Or.inr (Or.inl ⟨i, g⁻¹, ?_⟩)))
    funext k
    by_cases hki : k = i
    · subst hki
      simp [Function.update_apply, mul_assoc]
    · simp [Function.update_apply, hki]
  · refine .single (Or.inr (Or.inr (Or.inr ⟨i, j, ?_⟩)))
    funext k
    simp [Function.comp, Equiv.swap_apply_self]

theorem rtg_reverse {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep r s) : Relation.ReflTransGen ACStep s r := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (acStep_reverse hbc).trans ih

theorem mem_nc {n : ℕ} (s : Fin n → FreeGroup (Fin n)) (k : Fin n) :
    s k ∈ Subgroup.normalClosure (Set.range s) :=
  Subgroup.subset_normalClosure ⟨k, rfl⟩

theorem acStep_le {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    Subgroup.normalClosure (Set.range r) ≤ Subgroup.normalClosure (Set.range s) := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨k, rfl⟩
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · by_cases hk : k = i
    · subst hk
      have := Subgroup.inv_mem _ (mem_nc (Function.update r k (r k)⁻¹) k)
      simpa using this
    · have := mem_nc (Function.update r i (r i)⁻¹) k
      simpa [Function.update_apply, hk] using this
  · have hji : j ≠ i := Ne.symm hij
    have a := mem_nc (Function.update r i (r i * r j)) i
    have b := mem_nc (Function.update r i (r i * r j)) j
    by_cases hk : k = i
    · subst hk
      have := Subgroup.mul_mem _ a (Subgroup.inv_mem _ b)
      simpa [Function.update_apply, hji] using this
    · have := mem_nc (Function.update r i (r i * r j)) k
      simpa [Function.update_apply, hk] using this
  · by_cases hk : k = i
    · subst hk
      have a := mem_nc (Function.update r k (g * r k * g⁻¹)) k
      have := (Subgroup.normalClosure_normal (s := Set.range
        (Function.update r k (g * r k * g⁻¹)))).conj_mem _ a g⁻¹
      simpa [mul_assoc] using this
    · have := mem_nc (Function.update r i (g * r i * g⁻¹)) k
      simpa [Function.update_apply, hk] using this
  · have := mem_nc (r ∘ Equiv.swap i j) (Equiv.swap i j k)
    simpa [Function.comp, Equiv.swap_apply_self] using this

theorem rtg_preserves {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep r s) (hr : PresentsTrivial r) : PresentsTrivial s := by
  induction h with
  | refl => exact hr
  | tail _ hbc ih =>
    exact eq_top_iff.2 (le_trans (eq_top_iff.1 ih) (acStep_le hbc))

theorem basis_trivial (n : ℕ) : PresentsTrivial (fun i : Fin n => FreeGroup.of i) := by
  have h : Subgroup.closure (Set.range (FreeGroup.of : Fin n → FreeGroup (Fin n))) ≤
      Subgroup.normalClosure (Set.range fun i : Fin n => FreeGroup.of i) :=
    (Subgroup.closure_le _).2 Subgroup.subset_normalClosure
  rw [FreeGroup.closure_range_of] at h
  exact eq_top_iff.2 h

theorem orbit_subset (n : ℕ) : ACOrbit n ⊆ {r | PresentsTrivial r} :=
  fun _ hr => rtg_preserves hr (basis_trivial n)

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hnot⟩
  exact ⟨n, orbit_subset n, r, hr, fun hmem => hnot (rtg_reverse hmem)⟩

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, _, r, hr, hnot⟩
  exact ⟨n, r, hr, fun h => hnot (rtg_reverse h)⟩
