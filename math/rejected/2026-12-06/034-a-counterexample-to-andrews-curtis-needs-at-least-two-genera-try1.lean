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
/-- A counterexample to the Andrews–Curtis conjecture with at least two generators. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)

-- @@ Proof
def finOneToZ : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

def zToFinOne : Multiplicative ℤ →* FreeGroup (Fin 1) :=
  zpowersHom (FreeGroup (Fin 1)) (FreeGroup.of 0)

lemma finOneToZ_of (i : Fin 1) :
    finOneToZ (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ) := by
  first
  | simp [finOneToZ]
  | exact FreeGroup.lift.of
  | rfl

lemma zToFinOne_apply (y : Multiplicative ℤ) :
    zToFinOne y = FreeGroup.of 0 ^ Multiplicative.toAdd y := by
  first
  | rfl
  | simp [zToFinOne, zpowersHom_apply]
  | simp [zToFinOne]

theorem fin_one_trivializable (r : Fin 1 → FreeGroup (Fin 1)) (h : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have hψφ : zToFinOne.comp finOneToZ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    first
    | (rw [MonoidHom.comp_apply, MonoidHom.id_apply, finOneToZ_of, zToFinOne_apply,
        toAdd_ofAdd, zpow_one])
    | simp [finOneToZ_of, zToFinOne_apply]
  have hround : ∀ x, zToFinOne (finOneToZ x) = x := fun x => DFunLike.congr_fun hψφ x
  have h' : Subgroup.normalClosure (Set.range r) = ⊤ := h
  have hle : Subgroup.normalClosure (Set.range r) ≤
      (Subgroup.zpowers (finOneToZ (r 0))).comap finOneToZ := by
    haveI : ((Subgroup.zpowers (finOneToZ (r 0))).comap finOneToZ).Normal := by
      first
      | infer_instance
      | exact Subgroup.Normal.comap (Subgroup.normal_of_comm _) _
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _)
  have hmem : finOneToZ (FreeGroup.of 0) ∈ Subgroup.zpowers (finOneToZ (r 0)) := by
    have h0 : FreeGroup.of (0 : Fin 1) ∈ Subgroup.normalClosure (Set.range r) := by
      rw [h']; exact Subgroup.mem_top _
    exact Subgroup.mem_comap.mp (hle h0)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hk' : k * Multiplicative.toAdd (finOneToZ (r 0)) = 1 := by
    have h2 := congrArg Multiplicative.toAdd hk
    first
    | (rw [finOneToZ_of, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h2; exact h2)
    | simpa [finOneToZ_of] using h2
  have hm : Multiplicative.toAdd (finOneToZ (r 0)) = 1 ∨
      Multiplicative.toAdd (finOneToZ (r 0)) = -1 := by
    first
    | exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans hk')
    | exact Int.isUnit_iff.mp (isUnit_of_mul_eq_one_right _ _ hk')
    | exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ _ hk')
  have hr0 : r 0 = FreeGroup.of 0 ^ Multiplicative.toAdd (finOneToZ (r 0)) :=
    (hround (r 0)).symm.trans (zToFinOne_apply _)
  rcases hm with hm | hm
  · rw [hm, zpow_one] at hr0
    have hr : r = fun i => FreeGroup.of i := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hr0
    subst hr
    exact Relation.ReflTransGen.refl
  · rw [hm, zpow_neg_one] at hr0
    apply Relation.ReflTransGen.single
    refine Or.inl ⟨0, ?_⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [hr0]

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  match n, r, hr, hn with
  | 0, r, _, hn =>
      exfalso
      apply hn
      have hr0 : r = fun i => FreeGroup.of i := funext (fun i => Fin.elim0 i)
      subst hr0
      exact Relation.ReflTransGen.refl
  | 1, r, hr, hn => exact absurd (fin_one_trivializable r hr) hn
  | k + 2, r, hr, hn => exact ⟨k + 2, by omega, r, hr, hn⟩

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, _, r, hr, hn⟩
  exact ⟨n, r, hr, hn⟩
