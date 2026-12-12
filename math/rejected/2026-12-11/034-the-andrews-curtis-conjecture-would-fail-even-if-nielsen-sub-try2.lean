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
/-- Generator inversion `x_i ↦ x_i⁻¹`, as an endomorphism of the free group. -/
def nielsenInv {n : ℕ} (i : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Function.update (FreeGroup.of : Fin n → FreeGroup (Fin n)) i
    (FreeGroup.of i)⁻¹)

/-- Generator multiplication `x_i ↦ x_i x_j`. -/
def nielsenMul {n : ℕ} (i j : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Function.update (FreeGroup.of : Fin n → FreeGroup (Fin n)) i
    (FreeGroup.of i * FreeGroup.of j))

/-- Generator swap `x_i ↔ x_j`. -/
def nielsenSwap {n : ℕ} (i j : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (fun k => FreeGroup.of (Equiv.swap i j k))

/-- One elementary Nielsen substitution applied simultaneously to all relators. -/
def NielsenStep {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  (∃ i, s = fun k => nielsenInv i (r k)) ∨
  (∃ i j, i ≠ j ∧ s = fun k => nielsenMul i j (r k)) ∨
  (∃ i j, s = fun k => nielsenSwap i j (r k))

/-- Andrews–Curtis moves extended by elementary Nielsen substitutions of generators. -/
def ExtACStep {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  ACStep r s ∨ NielsenStep r s

/-- Some balanced presentation of the trivial group cannot be reduced to the trivial
presentation even by AC moves together with Nielsen substitutions of the generators. -/
def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ExtACStep r (fun i => FreeGroup.of i)

-- @@ Proof
theorem acStep_map {n : ℕ} (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    ACStep (fun k => φ (r k)) (fun k => φ (s k)) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · refine Or.inl ⟨i, ?_⟩
    funext k
    by_cases hk : k = i <;> simp [hk]
  · refine Or.inr (Or.inl ⟨i, j, hij, ?_⟩)
    funext k
    by_cases hk : k = i <;> simp [hk]
  · refine Or.inr (Or.inr (Or.inl ⟨i, φ g, ?_⟩))
    funext k
    by_cases hk : k = i <;> simp [hk]
  · exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))

theorem acReach_map {n : ℕ} (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    {r s : Fin n → FreeGroup (Fin n)} (h : Relation.ReflTransGen ACStep r s) :
    Relation.ReflTransGen ACStep (fun k => φ (r k)) (fun k => φ (s k)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (acStep_map φ hbc)

/-- Inverse of `x_i ↦ x_i x_j`, namely `x_i ↦ x_i x_j⁻¹`. -/
def nielsenMulInv {n : ℕ} (i j : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Function.update (FreeGroup.of : Fin n → FreeGroup (Fin n)) i
    (FreeGroup.of i * (FreeGroup.of j)⁻¹))

theorem nielsenInv_invol {n : ℕ} (i : Fin n) (x : FreeGroup (Fin n)) :
    nielsenInv i (nielsenInv i x) = x := by
  have h : (nielsenInv i).comp (nielsenInv i) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro k
    by_cases hk : k = i <;> simp [nielsenInv, hk]
  exact DFunLike.congr_fun h x

theorem nielsenSwap_invol {n : ℕ} (i j : Fin n) (x : FreeGroup (Fin n)) :
    nielsenSwap i j (nielsenSwap i j x) = x := by
  have h : (nielsenSwap i j).comp (nielsenSwap i j) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro k
    simp [nielsenSwap]
  exact DFunLike.congr_fun h x

theorem nielsenMul_undo {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : FreeGroup (Fin n)) :
    nielsenMulInv i j (nielsenMul i j x) = x := by
  have h : (nielsenMulInv i j).comp (nielsenMul i j) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro k
    by_cases hk : k = i <;>
      simp [nielsenMul, nielsenMulInv, hk, Ne.symm hij]
  exact DFunLike.congr_fun h x

theorem undo {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : NielsenStep r s) :
    ∃ ψ : FreeGroup (Fin n) →* FreeGroup (Fin n),
      (∀ k, ψ (s k) = r k) ∧
      Relation.ReflTransGen ACStep (fun k => ψ (FreeGroup.of k)) (fun k => FreeGroup.of k) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩
  · refine ⟨nielsenInv i, fun k => nielsenInv_invol i (r k), ?_⟩
    refine Relation.ReflTransGen.single (Or.inl ⟨i, ?_⟩)
    funext k
    by_cases hk : k = i <;> simp [nielsenInv, Function.update_apply, hk]
  · refine ⟨nielsenMulInv i j, fun k => nielsenMul_undo hij (r k), ?_⟩
    refine Relation.ReflTransGen.single (Or.inr (Or.inl ⟨i, j, hij, ?_⟩))
    funext k
    by_cases hk : k = i <;>
      simp [nielsenMulInv, Function.update_apply, hk, Ne.symm hij]
  · refine ⟨nielsenSwap i j, fun k => nielsenSwap_invol i j (r k), ?_⟩
    refine Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨i, j, ?_⟩)))
    funext k
    simp [nielsenSwap]

theorem ext_reach_imp {n : ℕ} {r : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ExtACStep r (fun k => FreeGroup.of k)) :
    Relation.ReflTransGen ACStep r (fun k => FreeGroup.of k) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hac _ ih =>
    rcases hac with hac | hn
    · exact Relation.ReflTransGen.head hac ih
    · obtain ⟨ψ, hψ, htriv⟩ := undo hn
      have hm := acReach_map ψ ih
      rw [funext hψ] at hm
      exact hm.trans htriv

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  exact ⟨n, r, hr, fun h => hn (ext_reach_imp h)⟩

theorem ext_of_ac {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep r s) : Relation.ReflTransGen ExtACStep r s := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (Or.inl hbc)

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, r, hr, hn⟩
  exact ⟨n, r, hr, fun h => hn (ext_of_ac h)⟩
