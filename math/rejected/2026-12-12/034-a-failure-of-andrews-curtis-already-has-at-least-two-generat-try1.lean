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
/-- `r` is a balanced presentation of the trivial group not AC-reducible to the trivial one. -/
def IsACCounterexample {n : ℕ} (r : Fin n → FreeGroup (Fin n)) : Prop :=
  PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)

def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Set.Infinite {r : Fin n → FreeGroup (Fin n) | IsACCounterexample r}

-- @@ Proof
/-- Exponent-sum homomorphism. -/
def ExpSum (n : ℕ) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

lemma expSum_of (n : ℕ) (i : Fin n) :
    ExpSum n (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [ExpSum]

lemma exists_expSum_ne {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (hP : PresentsTrivial r)
    (i0 : Fin n) : ∃ i, ExpSum n (r i) ≠ 1 := by
  by_contra h
  push_neg at h
  have hle : Subgroup.normalClosure (Set.range r) ≤ (ExpSum n).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact (ExpSum n).mem_ker.mpr (h i)
  have hP' : Subgroup.normalClosure (Set.range r) = ⊤ := hP
  rw [hP'] at hle
  have h0 : FreeGroup.of i0 ∈ (ExpSum n).ker := hle (by simp)
  rw [MonoidHom.mem_ker, expSum_of] at h0
  have h3 := congrArg Multiplicative.toAdd h0
  simp at h3

lemma no_cex_zero (r : Fin 0 → FreeGroup (Fin 0)) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have hr : r = fun i => FreeGroup.of i := funext (fun i => i.elim0)
  subst hr
  exact Relation.ReflTransGen.refl

lemma fin1_form (x : FreeGroup (Fin 1)) : ∃ k : ℤ, x = FreeGroup.of 0 ^ k := by
  refine FreeGroup.induction_on x ?_ ?_ ?_ ?_
  · exact ⟨0, (zpow_zero _).symm⟩
  · intro a
    obtain rfl : a = 0 := Subsingleton.elim a 0
    exact ⟨1, (zpow_one _).symm⟩
  · rintro a ⟨k, hk⟩
    exact ⟨-k, by rw [hk, zpow_neg]⟩
  · rintro a b ⟨k, hk⟩ ⟨m, hm⟩
    exact ⟨k + m, by rw [hk, hm, zpow_add]⟩

lemma no_cex_one (r : Fin 1 → FreeGroup (Fin 1)) (hP : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  obtain ⟨k, hk⟩ := fin1_form (r 0)
  haveI hnorm : (Subgroup.zpowers (FreeGroup.of (0 : Fin 1) ^ k)).Normal := by
    constructor
    intro a ha g
    obtain ⟨m, rfl⟩ := fin1_form g
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hc : Commute (FreeGroup.of (0 : Fin 1) ^ m) ((FreeGroup.of (0 : Fin 1) ^ k) ^ j) :=
      (Commute.zpow_zpow_self (FreeGroup.of (0 : Fin 1)) m k).zpow_right j
    rw [hc.eq, mul_inv_cancel_right]
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩
  have hle : Subgroup.normalClosure (Set.range r) ≤
      Subgroup.zpowers (FreeGroup.of (0 : Fin 1) ^ k) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hk]
    exact Subgroup.mem_zpowers _
  have hP' : Subgroup.normalClosure (Set.range r) = ⊤ := hP
  rw [hP'] at hle
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
    (hle (by simp : FreeGroup.of (0 : Fin 1) ∈ (⊤ : Subgroup (FreeGroup (Fin 1)))))
  rw [← zpow_mul] at hj
  have h2 := congrArg (fun x => Multiplicative.toAdd (ExpSum 1 x)) hj
  simp only [map_zpow, expSum_of, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with rfl | rfl
  · have hr : r = fun i => FreeGroup.of i := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hk, zpow_one]
    subst hr
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    left
    refine ⟨0, ?_⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [hk]

/-- Replace relator `j` by `r j * r i ^ k`. -/
def fam {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (k : ℕ) :
    Fin n → FreeGroup (Fin n) :=
  Function.update r j (r j * r i ^ k)

lemma fam_j {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (k : ℕ) :
    fam r i j k j = r j * r i ^ k := by
  simp [fam]

lemma fam_i {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (k : ℕ) (h : j ≠ i) :
    fam r i j k i = r i := by
  simp [fam, h.symm]

lemma fam_other {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (k : ℕ) (l : Fin n)
    (hl : l ≠ j) : fam r i j k l = r l := by
  simp [fam, hl]

lemma fam_succ {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (k : ℕ) (h : j ≠ i) :
    fam r i j (k + 1) =
      Function.update (fam r i j k) j (fam r i j k j * fam r i j k i) := by
  rw [fam_j, fam_i r i j k h]
  unfold fam
  rw [Function.update_idem, pow_succ, mul_assoc]

lemma fam_reach {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (h : j ≠ i) (k : ℕ) :
    Relation.ReflTransGen ACStep r (fam r i j k) := by
  induction k with
  | zero =>
    unfold fam
    simp only [pow_zero, mul_one, Function.update_eq_self]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine Relation.ReflTransGen.tail ih ?_
    right; left
    exact ⟨j, i, h, fam_succ r i j k h⟩

lemma fam_presents {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (hP : PresentsTrivial r)
    (i j : Fin n) (h : j ≠ i) (k : ℕ) : PresentsTrivial (fam r i j k) := by
  have hP' : Subgroup.normalClosure (Set.range r) = ⊤ := hP
  show Subgroup.normalClosure (Set.range (fam r i j k)) = ⊤
  rw [eq_top_iff, ← hP']
  apply Subgroup.normalClosure_le_normal
  have hmem : ∀ m, fam r i j k m ∈ Subgroup.normalClosure (Set.range (fam r i j k)) :=
    fun m => Subgroup.subset_normalClosure ⟨m, rfl⟩
  rintro _ ⟨l, rfl⟩
  by_cases hl : l = j
  · subst hl
    have h1 := hmem l
    rw [fam_j] at h1
    have h2 := hmem i
    rw [fam_i r i l k h] at h2
    have h3 := mul_mem h1 (inv_mem (pow_mem h2 k))
    rwa [mul_inv_cancel_right] at h3
  · have h1 := hmem l
    rwa [fam_other r i j k l hl] at h1

lemma infinite_of_cex {n : ℕ} (h2 : 2 ≤ n) (r : Fin n → FreeGroup (Fin n))
    (hP : PresentsTrivial r)
    (hN : ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)) :
    Set.Infinite {r : Fin n → FreeGroup (Fin n) | IsACCounterexample r} := by
  obtain ⟨i, hi⟩ := exists_expSum_ne r hP ⟨0, by omega⟩
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
  obtain ⟨j, hji⟩ := exists_ne i
  have hne : Multiplicative.toAdd (ExpSum n (r i)) ≠ 0 := by
    intro h0
    apply hi
    rw [← ofAdd_toAdd (ExpSum n (r i)), h0, ofAdd_zero]
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => fam r i j k)
  · intro a b hab
    have hj := congrFun hab j
    simp only [fam_j] at hj
    have hpow := mul_left_cancel hj
    have h3 : Multiplicative.toAdd (ExpSum n (r i ^ a)) =
        Multiplicative.toAdd (ExpSum n (r i ^ b)) := by rw [hpow]
    simp only [map_pow, toAdd_pow, nsmul_eq_mul] at h3
    have h4 := mul_right_cancel₀ hne h3
    exact_mod_cast h4
  · intro k
    show PresentsTrivial (fam r i j k) ∧
      ¬ Relation.ReflTransGen ACStep (fam r i j k) (fun i => FreeGroup.of i)
    exact ⟨fam_presents r hP i j hji k,
      fun h => hN (Relation.ReflTransGen.trans (fam_reach r i j hji k) h)⟩

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hP, hN⟩
  rcases n with _ | _ | n
  · exact absurd (no_cex_zero r) hN
  · exact absurd (no_cex_one r hP) hN
  · exact ⟨n + 2, by omega, infinite_of_cex (by omega) r hP hN⟩

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, -, h⟩
  obtain ⟨r, hr⟩ := h.nonempty
  have hr' : PresentsTrivial r ∧
      ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := hr
  exact ⟨n, r, hr'.1, hr'.2⟩
