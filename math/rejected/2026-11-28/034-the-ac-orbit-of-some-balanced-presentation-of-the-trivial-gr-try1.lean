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
/-- Some balanced presentation of the trivial group has a forward AC orbit disjoint from
the forward AC orbit of the standard presentation `⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩`. -/
def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧
    ∀ s : Fin n → FreeGroup (Fin n), Relation.ReflTransGen ACStep r s →
      ¬ Relation.ReflTransGen ACStep (fun i => FreeGroup.of i) s

-- @@ Proof
lemma step_inv {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i : Fin n) :
    ACStep r (Function.update r i (r i)⁻¹) :=
  Or.inl ⟨i, rfl⟩

lemma step_mul {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (h : i ≠ j) :
    ACStep r (Function.update r i (r i * r j)) :=
  Or.inr (Or.inl ⟨i, j, h, rfl⟩)

lemma step_symm {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    Relation.ReflTransGen ACStep s r := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · refine Relation.ReflTransGen.single (Or.inl ⟨i, ?_⟩)
    funext k
    by_cases hk : k = i
    · subst hk
      simp [Function.update_apply]
    · simp [Function.update_apply, hk]
  · have hji : j ≠ i := Ne.symm hij
    exact ((Relation.ReflTransGen.single
      (step_inv (Function.update r i (r i * r j)) j)).tail (step_mul _ i j hij)).tail
      (Or.inl ⟨j, by
        funext k
        by_cases hk : k = i
        · subst hk
          simp [Function.update_apply, hij, hji]
        · by_cases hk' : k = j
          · subst hk'
            simp [Function.update_apply, hij, hji]
          · simp [Function.update_apply, hk, hk']⟩)
  · refine Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨i, g⁻¹, ?_⟩)))
    funext k
    by_cases hk : k = i
    · subst hk
      simp [Function.update_apply, mul_assoc]
    · simp [Function.update_apply, hk]
  · refine Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨i, j, ?_⟩)))
    funext k
    simp [Function.comp_apply, Equiv.swap_apply_self]

lemma rtg_symm {n : ℕ} {a b : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep a b) : Relation.ReflTransGen ACStep b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (step_symm hbc).trans ih

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  exact ⟨n, r, hr, fun s hrs hts => hn (hrs.trans (rtg_symm hts))⟩

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, r, hr, hres⟩
  exact ⟨n, r, hr, fun h => hres r Relation.ReflTransGen.refl (rtg_symm h)⟩
