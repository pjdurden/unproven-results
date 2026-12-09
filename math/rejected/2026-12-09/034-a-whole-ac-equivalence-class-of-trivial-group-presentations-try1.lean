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
/-- The standard presentation `⟨x₁,…,xₙ ∣ x₁,…,xₙ⟩`, given by its list of relators. -/
def stdPres (n : ℕ) : Fin n → FreeGroup (Fin n) := fun i => FreeGroup.of i

def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧
    ∀ s : Fin n → FreeGroup (Fin n), Relation.ReflTransGen ACStep r s →
      PresentsTrivial s ∧
      ¬ Relation.ReflTransGen ACStep s (fun i => FreeGroup.of i) ∧
      ¬ Relation.ReflTransGen ACStep (fun i => FreeGroup.of i) s

-- @@ Proof
lemma mul_step_rev {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (hij : i ≠ j) :
    Relation.ReflTransGen ACStep (Function.update r i (r i * r j)) r := by
  have h1 : ACStep (Function.update r i (r i * r j))
      (Function.update (Function.update r i (r i * r j)) j (r j)⁻¹) := by
    refine Or.inl ⟨j, ?_⟩
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  have h2 : ACStep (Function.update (Function.update r i (r i * r j)) j (r j)⁻¹)
      (Function.update (Function.update (Function.update r i (r i * r j)) j (r j)⁻¹) i
        (r i)) := by
    refine Or.inr (Or.inl ⟨i, j, hij, ?_⟩)
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  have h3 : ACStep (Function.update (Function.update (Function.update r i (r i * r j)) j
      (r j)⁻¹) i (r i)) r := by
    refine Or.inl ⟨j, ?_⟩
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  exact ((Relation.ReflTransGen.single h1).tail h2).tail h3

lemma step_rev {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    Relation.ReflTransGen ACStep s r := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · refine Relation.ReflTransGen.single (Or.inl ⟨i, ?_⟩)
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  · exact mul_step_rev r i j hij
  · refine Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨i, g⁻¹, ?_⟩)))
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all [mul_assoc]
  · refine Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨i, j, ?_⟩)))
    funext k
    simp

lemma rtg_rev {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep r s) : Relation.ReflTransGen ACStep s r := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (step_rev hbc).trans ih

lemma step_le {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    Subgroup.normalClosure (Set.range s) ≤ Subgroup.normalClosure (Set.range r) := by
  have mem : ∀ k, r k ∈ Subgroup.normalClosure (Set.range r) :=
    fun k => Subgroup.subset_normalClosure ⟨k, rfl⟩
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨k, rfl⟩
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · simp only [Function.update_apply]
    split_ifs
    · exact inv_mem (mem i)
    · exact mem k
  · simp only [Function.update_apply]
    split_ifs
    · exact mul_mem (mem i) (mem j)
    · exact mem k
  · simp only [Function.update_apply]
    split_ifs
    · exact (inferInstance : (Subgroup.normalClosure (Set.range r)).Normal).conj_mem _
        (mem i) g
    · exact mem k
  · exact mem (Equiv.swap i j k)

lemma rtg_le {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep r s) :
    Subgroup.normalClosure (Set.range s) ≤ Subgroup.normalClosure (Set.range r) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (step_le hbc).trans ih

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hnot⟩
  refine ⟨n, r, hr, fun s hs => ⟨?_, ?_, ?_⟩⟩
  · unfold PresentsTrivial at hr ⊢
    rw [eq_top_iff, ← hr]
    exact rtg_le (rtg_rev hs)
  · exact fun h => hnot (hs.trans h)
  · exact fun h => hnot (hs.trans (rtg_rev h))

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, r, hr, h⟩
  exact ⟨n, r, hr, (h r Relation.ReflTransGen.refl).2.1⟩
