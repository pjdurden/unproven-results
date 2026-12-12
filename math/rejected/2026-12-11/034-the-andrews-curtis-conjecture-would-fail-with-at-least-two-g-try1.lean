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
/-- The Andrews–Curtis conjecture fails in rank at least two. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)

-- @@ Proof
lemma fg1_zpowers : ∀ x : FreeGroup (Fin 1), ∃ k : ℤ, FreeGroup.of (0 : Fin 1) ^ k = x := by
  intro x
  have h : x ∈ Subgroup.zpowers (FreeGroup.of (0 : Fin 1)) := by
    rw [Subgroup.zpowers_eq_closure]
    have hr : ({FreeGroup.of (0 : Fin 1)} : Set (FreeGroup (Fin 1)))
        = Set.range FreeGroup.of := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨0, rfl⟩
      · rintro ⟨i, rfl⟩
        rw [Subsingleton.elim i 0]
        exact Set.mem_singleton _
    rw [hr, FreeGroup.closure_range_of]
    exact Subgroup.mem_top x
  exact Subgroup.mem_zpowers_iff.mp h

lemma gen_of_trivial (w : FreeGroup (Fin 1))
    (h : Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 1))) = ⊤) :
    w = FreeGroup.of 0 ∨ w = (FreeGroup.of 0)⁻¹ := by
  obtain ⟨m, rfl⟩ := fg1_zpowers w
  have hcomm : ∀ x y : FreeGroup (Fin 1), x * y = y * x := by
    intro x y
    obtain ⟨i, rfl⟩ := fg1_zpowers x
    obtain ⟨j, rfl⟩ := fg1_zpowers y
    rw [← zpow_add, ← zpow_add, add_comm]
  have hN : (Subgroup.zpowers (FreeGroup.of (0 : Fin 1) ^ m)).Normal :=
    ⟨fun x hx g => by
      rw [hcomm g x]
      simpa using hx⟩
  haveI := hN
  have hle : Subgroup.normalClosure ({FreeGroup.of (0 : Fin 1) ^ m} : Set (FreeGroup (Fin 1)))
      ≤ Subgroup.zpowers (FreeGroup.of (0 : Fin 1) ^ m) :=
    Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers _))
  have ha : FreeGroup.of (0 : Fin 1) ∈ Subgroup.zpowers (FreeGroup.of (0 : Fin 1) ^ m) :=
    hle (by rw [h]; exact Subgroup.mem_top _)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp ha
  rw [← zpow_mul] at hj
  have key := congrArg (fun x => Multiplicative.toAdd
      (FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) x)) hj
  have hmj : m * j = 1 := by simpa using key
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmj with rfl | rfl
  · left; exact zpow_one _
  · right; exact zpow_neg_one _

lemma ac_one (r : Fin 1 → FreeGroup (Fin 1)) (hr : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have hrange : Set.range r = {r 0} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0]
      exact Set.mem_singleton _
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨0, hy.symm⟩
  have h : Subgroup.normalClosure ({r 0} : Set (FreeGroup (Fin 1))) = ⊤ := by
    rw [← hrange]; exact hr
  have hfun : ∀ s : Fin 1 → FreeGroup (Fin 1), s 0 = FreeGroup.of 0 →
      s = fun i => FreeGroup.of i := by
    intro s hs
    funext i
    rw [Subsingleton.elim i 0]
    exact hs
  rcases gen_of_trivial (r 0) h with h1 | h1
  · have e := hfun r h1
    subst e
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    left
    refine ⟨0, ?_⟩
    exact (hfun (Function.update r 0 (r 0)⁻¹) (by simp [h1])).symm

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hnot⟩
  rcases n with _ | _ | n
  · exfalso
    apply hnot
    have e : r = fun i => FreeGroup.of i := funext (fun i => i.elim0)
    subst e
    exact Relation.ReflTransGen.refl
  · exfalso
    exact hnot (ac_one r hr)
  · exact ⟨_, by omega, r, hr, hnot⟩

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, _, r, hr, hnot⟩
  exact ⟨n, r, hr, hnot⟩
