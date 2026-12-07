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
/-- Total exponent sum of a word in the free group: every generator is sent to `1 : ℤ`. -/
def expSum (n : ℕ) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

/-- For some `n ≥ 2`, AC counterexamples on `n` generators exist with a relator of
arbitrarily large absolute exponent sum (hence infinitely many, of unbounded length). -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∀ N : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) ∧
    ∃ i, (N : ℤ) ≤ |Multiplicative.toAdd (expSum n (r i))|

-- @@ Proof
lemma expSum_of (n : ℕ) (a : Fin n) :
    expSum n (FreeGroup.of a) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [expSum]

lemma pt_mul {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (hr : PresentsTrivial r) : PresentsTrivial (Function.update r i (r i * r j)) := by
  have hr' : Subgroup.normalClosure (Set.range r) = ⊤ := hr
  show Subgroup.normalClosure (Set.range (Function.update r i (r i * r j))) = ⊤
  rw [eq_top_iff, ← hr']
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨k, rfl⟩
  by_cases hk : k = i
  · rw [hk]
    have hsi : Function.update r i (r i * r j) i = r i * r j := by simp
    have hsj : Function.update r i (r i * r j) j = r j := by
      simp [Function.update_apply, Ne.symm hij]
    have h1 : Function.update r i (r i * r j) i ∈
        Subgroup.normalClosure (Set.range (Function.update r i (r i * r j))) :=
      Subgroup.subset_normalClosure (Set.mem_range_self i)
    have h2 : Function.update r i (r i * r j) j ∈
        Subgroup.normalClosure (Set.range (Function.update r i (r i * r j))) :=
      Subgroup.subset_normalClosure (Set.mem_range_self j)
    have hmem := mul_mem h1 (inv_mem h2)
    rw [hsi, hsj, mul_inv_cancel_right] at hmem
    exact hmem
  · have hsk : Function.update r i (r i * r j) k = r k := by
      simp [Function.update_apply, hk]
    rw [← hsk]
    exact Subgroup.subset_normalClosure (Set.mem_range_self k)

lemma iter_eq {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (hij : i ≠ j) (k : ℕ) :
    Function.update r i (r i * r j ^ (k + 1)) =
      Function.update (Function.update r i (r i * r j ^ k)) i
        ((Function.update r i (r i * r j ^ k)) i * (Function.update r i (r i * r j ^ k)) j) := by
  rw [Function.update_idem]
  congr 1
  simp [Function.update_apply, Ne.symm hij, pow_succ, mul_assoc]

lemma reach {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (hij : i ≠ j) (k : ℕ) :
    Relation.ReflTransGen ACStep r (Function.update r i (r i * r j ^ k)) ∧
      (PresentsTrivial r → PresentsTrivial (Function.update r i (r i * r j ^ k))) := by
  induction k with
  | zero =>
    have h0 : Function.update r i (r i * r j ^ 0) = r := by simp
    rw [h0]
    exact ⟨Relation.ReflTransGen.refl, id⟩
  | succ k ih =>
    rw [iter_eq r i j hij k]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h1.tail ?_, fun hr => pt_mul _ i j hij (h2 hr)⟩
    show ACStep _ _
    exact Or.inr (Or.inl ⟨i, j, hij, rfl⟩)

lemma expSum_one_inj : Function.Injective (expSum 1) := by
  have h : (zpowersHom (FreeGroup (Fin 1)) (FreeGroup.of 0)).comp (expSum 1)
      = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    rw [Subsingleton.elim a 0]
    simp [expSum]
  intro x y hxy
  have hx := DFunLike.congr_fun h x
  have hy := DFunLike.congr_fun h y
  rw [MonoidHom.comp_apply, MonoidHom.id_apply] at hx hy
  rw [← hx, ← hy, hxy]

lemma one_gen (r : Fin 1 → FreeGroup (Fin 1)) (h : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have h' : Subgroup.normalClosure (Set.range r) = ⊤ := h
  have hinj : Function.Injective (expSum 1) := expSum_one_inj
  have hcomm : ∀ g x : FreeGroup (Fin 1), g * x * g⁻¹ = x := by
    intro g x
    apply hinj
    rw [map_mul, map_mul, map_inv, mul_comm (expSum 1 g) (expSum 1 x), mul_inv_cancel_right]
  haveI hN : (Subgroup.zpowers (r 0)).Normal := ⟨fun x hx g => by rw [hcomm]; exact hx⟩
  have hle : Subgroup.normalClosure (Set.range r) ≤ Subgroup.zpowers (r 0) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact Subgroup.mem_zpowers _
  have hmem : FreeGroup.of (0 : Fin 1) ∈ Subgroup.zpowers (r 0) := by
    apply hle
    rw [h']
    exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hk' : k * Multiplicative.toAdd (expSum 1 (r 0)) = 1 := by
    have := congrArg (fun g => Multiplicative.toAdd (expSum 1 g)) hk
    simpa [expSum_of, smul_eq_mul] using this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hk' with ⟨_, h1⟩ | ⟨_, h1⟩
  · have hw : r 0 = FreeGroup.of 0 :=
      hinj (by rw [expSum_of, ← h1, ofAdd_toAdd])
    have hr : r = fun i => FreeGroup.of i := by
      funext i
      rw [Subsingleton.elim i 0]
      exact hw
    subst hr
    exact Relation.ReflTransGen.refl
  · have hw : r 0 = (FreeGroup.of 0)⁻¹ :=
      hinj (by rw [map_inv, expSum_of, ← ofAdd_neg, ← h1, ofAdd_toAdd])
    have hr : Function.update r 0 (r 0)⁻¹ = fun i => FreeGroup.of i := by
      funext i
      rw [Subsingleton.elim i 0]
      simp [hw]
    apply Relation.ReflTransGen.single
    show ACStep _ _
    exact Or.inl ⟨0, hr.symm⟩

lemma int_bound (N k : ℕ) (A M : ℤ) (hk : (N : ℤ) + |A| ≤ k) (hM : M ≠ 0) :
    (N : ℤ) ≤ |A + (k : ℤ) * M| := by
  have hA1 := le_abs_self A
  have hA2 := neg_abs_le A
  have hk0 : (0 : ℤ) ≤ k := by positivity
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · have h1 : (0 : ℤ) ≤ (k : ℤ) * (-M - 1) := mul_nonneg hk0 (by omega)
    have : (N : ℤ) ≤ -(A + (k : ℤ) * M) := by nlinarith
    exact this.trans (neg_le_abs _)
  · have h1 : (0 : ℤ) ≤ (k : ℤ) * (M - 1) := mul_nonneg hk0 (by omega)
    have : (N : ℤ) ≤ A + (k : ℤ) * M := by nlinarith
    exact this.trans (le_abs_self _)

lemma big (n : ℕ) (hn : 2 ≤ n) (r : Fin n → FreeGroup (Fin n)) (hpt : PresentsTrivial r)
    (hnot : ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)) (N : ℕ) :
    ∃ s : Fin n → FreeGroup (Fin n), PresentsTrivial s ∧
      ¬ Relation.ReflTransGen ACStep s (fun i => FreeGroup.of i) ∧
      ∃ i, (N : ℤ) ≤ |Multiplicative.toAdd (expSum n (s i))| := by
  have hpt' : Subgroup.normalClosure (Set.range r) = ⊤ := hpt
  obtain ⟨j, hj⟩ : ∃ j, expSum n (r j) ≠ 1 := by
    by_contra hall
    push_neg at hall
    have hle : Subgroup.normalClosure (Set.range r) ≤ (expSum n).ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨j, rfl⟩
      exact (MonoidHom.mem_ker).2 (hall j)
    have h0 : FreeGroup.of (⟨0, by omega⟩ : Fin n) ∈ (expSum n).ker := by
      apply hle
      rw [hpt']
      exact Subgroup.mem_top _
    rw [MonoidHom.mem_ker, expSum_of] at h0
    simp at h0
  have hm : Multiplicative.toAdd (expSum n (r j)) ≠ 0 := fun h => hj (by simpa using h)
  obtain ⟨i, hij⟩ : ∃ i : Fin n, i ≠ j := by
    by_cases hj0 : (j : ℕ) = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      rw [← h] at hj0
      simp at hj0
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      rw [← h] at hj0
      simp at hj0
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (N : ℤ) + |Multiplicative.toAdd (expSum n (r i))| ≤ k :=
    ⟨((N : ℤ) + |Multiplicative.toAdd (expSum n (r i))|).toNat, Int.self_le_toNat _⟩
  obtain ⟨hreach, hptk⟩ := reach r i j hij k
  refine ⟨_, hptk hpt, fun h => hnot (hreach.trans h), i, ?_⟩
  have key : Multiplicative.toAdd (expSum n (Function.update r i (r i * r j ^ k) i))
      = Multiplicative.toAdd (expSum n (r i)) +
          (k : ℤ) * Multiplicative.toAdd (expSum n (r j)) := by
    simp [nsmul_eq_mul]
  rw [key]
  exact int_bound N k _ _ hk hm

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hpt, hnot⟩
  rcases n with _ | _ | n
  · exfalso
    have hr : r = fun i => FreeGroup.of i := funext (fun i => i.elim0)
    subst hr
    exact hnot Relation.ReflTransGen.refl
  · exact absurd (one_gen r hpt) hnot
  · exact ⟨n + 2, by omega, big (n + 2) (by omega) r hpt hnot⟩

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, _, h⟩
  obtain ⟨r, h1, h2, _⟩ := h 0
  exact ⟨n, r, h1, h2⟩
