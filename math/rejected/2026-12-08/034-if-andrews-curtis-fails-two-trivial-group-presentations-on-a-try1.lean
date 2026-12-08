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
/-- Two lists of relators are joined by a chain of AC moves, each used forwards or backwards. -/
def ACConnected {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  Relation.ReflTransGen (fun a b => ACStep a b ∨ ACStep b a) r s

def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r s : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ PresentsTrivial s ∧ ¬ ACConnected r s

-- @@ Proof
theorem step_symm {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    Relation.ReflTransGen ACStep s r := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · refine Relation.ReflTransGen.single (Or.inl ⟨i, ?_⟩)
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [hk]
  · have h1 : ACStep (Function.update r i (r i * r j))
        (Function.update (Function.update r i (r i * r j)) j
          ((Function.update r i (r i * r j)) j)⁻¹) := Or.inl ⟨j, rfl⟩
    have h2 : ACStep (Function.update (Function.update r i (r i * r j)) j
          ((Function.update r i (r i * r j)) j)⁻¹) (Function.update r j (r j)⁻¹) := by
      refine Or.inr (Or.inl ⟨i, j, hij, ?_⟩)
      funext k
      rcases eq_or_ne k i with rfl | hki
      · simp [Function.update_apply, hij, Ne.symm hij]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [Function.update_apply, hij, Ne.symm hij, hki, Ne.symm hki]
        · simp [Function.update_apply, hki, hkj, Ne.symm hki, Ne.symm hkj]
    have h3 : ACStep (Function.update r j (r j)⁻¹) r := by
      refine Or.inl ⟨j, ?_⟩
      funext k
      rcases eq_or_ne k j with rfl | hk
      · simp
      · simp [hk]
    exact ((Relation.ReflTransGen.single h1).tail h2).tail h3
  · refine Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨i, g⁻¹, ?_⟩)))
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp [mul_assoc]
    · simp [hk]
  · exact Relation.ReflTransGen.single
      (Or.inr (Or.inr (Or.inr ⟨i, j, by funext k; simp⟩)))

theorem connected_reach {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACConnected r s) :
    Relation.ReflTransGen ACStep r s := by
  unfold ACConnected at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with h' | h'
    · exact ih.tail h'
    · exact ih.trans (step_symm h')

theorem triv_presents (n : ℕ) : PresentsTrivial (fun i : Fin n => FreeGroup.of i) := by
  unfold PresentsTrivial
  rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin n)]
  exact (Subgroup.closure_le _).2 Subgroup.subset_normalClosure

def deg1 (g : FreeGroup (Fin 1)) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) g)

theorem deg1_zpow (m : ℤ) : deg1 (FreeGroup.of (0 : Fin 1) ^ m) = m := by
  simp [deg1]

theorem one_case (r : Fin 1 → FreeGroup (Fin 1)) (hr : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have hrange : Set.range (FreeGroup.of : Fin 1 → FreeGroup (Fin 1))
      = {FreeGroup.of (0 : Fin 1)} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      rw [Fin.fin_one_eq_zero i]
      exact Set.mem_singleton _
    · intro hy
      exact ⟨0, (Set.mem_singleton_iff.1 hy).symm⟩
  have hpow : ∀ g : FreeGroup (Fin 1), ∃ m : ℤ, FreeGroup.of (0 : Fin 1) ^ m = g := by
    intro g
    have hg : g ∈ Subgroup.closure ({FreeGroup.of (0 : Fin 1)} : Set (FreeGroup (Fin 1))) := by
      rw [← hrange, FreeGroup.closure_range_of]
      exact Subgroup.mem_top g
    exact Subgroup.mem_closure_singleton.1 hg
  have hcomm : ∀ a b : FreeGroup (Fin 1), a * b = b * a := by
    intro a b
    obtain ⟨p, rfl⟩ := hpow a
    obtain ⟨q, rfl⟩ := hpow b
    rw [← zpow_add, ← zpow_add, add_comm]
  have hN : (Subgroup.zpowers (r 0)).Normal :=
    ⟨fun a ha g => by rw [hcomm g a, mul_inv_cancel_right]; exact ha⟩
  have hsub : Set.range r ⊆ Subgroup.zpowers (r 0) := by
    rintro y ⟨i, rfl⟩
    rw [Fin.fin_one_eq_zero i]
    exact Subgroup.mem_zpowers _
  have hr' : Subgroup.normalClosure (Set.range r) = ⊤ := hr
  have h0 : FreeGroup.of (0 : Fin 1) ∈ Subgroup.zpowers (r 0) :=
    Subgroup.normalClosure_le_normal hsub (by rw [hr']; exact Subgroup.mem_top _)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h0
  obtain ⟨m, hm⟩ := hpow (r 0)
  have hmk : m * k = 1 := by
    have e := congrArg deg1 hk
    rw [← hm, ← zpow_mul, deg1_zpow] at e
    have e1 : deg1 (FreeGroup.of (0 : Fin 1)) = 1 := by
      simpa using deg1_zpow 1
    rw [e1] at e
    exact e
  have hm1 : m = 1 ∨ m = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmk
  rcases hm1 with rfl | rfl
  · have this : r = fun i => FreeGroup.of i := by
      funext i
      rw [Fin.fin_one_eq_zero i, ← hm, zpow_one]
    subst this
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine Or.inl ⟨0, ?_⟩
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp [← hm]

theorem small_case {n : ℕ} (hn : n < 2) (r : Fin n → FreeGroup (Fin n))
    (hr : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  obtain _ | _ | n := n
  · have this : r = fun i => FreeGroup.of i := funext fun i => i.elim0
    subst this
    exact Relation.ReflTransGen.refl
  · exact one_case r hr
  · exact absurd hn (by omega)

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  have h2 : 2 ≤ n := by
    by_contra h
    exact hn (small_case (by omega) r hr)
  refine ⟨n, h2, r, fun i => FreeGroup.of i, hr, triv_presents n, ?_⟩
  intro hc
  exact hn (connected_reach hc)

theorem lift_or {n : ℕ} {a b : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep a b) : ACConnected a b := by
  unfold ACConnected
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (Or.inl hbc)

theorem conn_symm {n : ℕ} {a b : Fin n → FreeGroup (Fin n)}
    (h : ACConnected a b) : ACConnected b a := by
  unfold ACConnected at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine Relation.ReflTransGen.head ?_ ih
    show ACStep _ _ ∨ ACStep _ _
    exact Or.symm hbc

theorem conn_trans {n : ℕ} {a b c : Fin n → FreeGroup (Fin n)}
    (h1 : ACConnected a b) (h2 : ACConnected b c) : ACConnected a c := by
  unfold ACConnected at h1 h2 ⊢
  exact h1.trans h2

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, _, r, s, hr, hs, hc⟩
  by_cases h1 : Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)
  · by_cases h2 : Relation.ReflTransGen ACStep s (fun i => FreeGroup.of i)
    · exfalso
      exact hc (conn_trans (lift_or h1) (conn_symm (lift_or h2)))
    · exact ⟨n, s, hs, h2⟩
  · exact ⟨n, r, hr, h1⟩
