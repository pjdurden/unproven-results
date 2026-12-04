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
/-- Some balanced presentation of the trivial group with at least two generators
cannot be reduced to the trivial presentation by Andrews–Curtis moves. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)

-- @@ Proof
lemma rank0_ac (r : Fin 0 → FreeGroup (Fin 0)) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have h : r = fun i => FreeGroup.of i := funext (fun i => i.elim0)
  subst h
  exact Relation.ReflTransGen.refl

lemma fin1_all_pow (x : FreeGroup (Fin 1)) :
    ∃ k : ℤ, (FreeGroup.of (0 : Fin 1)) ^ k = x := by
  have h : x ∈ Subgroup.zpowers (FreeGroup.of (0 : Fin 1)) := by
    rw [Subgroup.zpowers_eq_closure]
    have hs : ({FreeGroup.of (0 : Fin 1)} : Set (FreeGroup (Fin 1)))
        = Set.range FreeGroup.of := by
      ext y
      constructor
      · rintro rfl
        exact ⟨0, rfl⟩
      · rintro ⟨i, rfl⟩
        obtain rfl : i = 0 := Subsingleton.elim i 0
        exact Set.mem_singleton _
    rw [hs, FreeGroup.closure_range_of]
    exact Subgroup.mem_top x
  exact Subgroup.mem_zpowers_iff.mp h

lemma fin1_comm (a b : FreeGroup (Fin 1)) : a * b = b * a := by
  obtain ⟨k, rfl⟩ := fin1_all_pow a
  obtain ⟨l, rfl⟩ := fin1_all_pow b
  rw [← zpow_add, ← zpow_add, add_comm]

def phi : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

lemma phi_of : phi (FreeGroup.of (0 : Fin 1)) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [phi]

lemma phi_pow (k : ℤ) :
    Multiplicative.toAdd (phi ((FreeGroup.of (0 : Fin 1)) ^ k)) = k := by
  rw [map_zpow, phi_of, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]

lemma rank1_ac (r : Fin 1 → FreeGroup (Fin 1)) (hr : PresentsTrivial r) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have hN : (Subgroup.zpowers (r 0)).Normal :=
    ⟨fun n hn g => by
      rw [fin1_comm g n, mul_assoc, mul_inv_cancel, mul_one]
      exact hn⟩
  have hle : Subgroup.normalClosure (Set.range r) ≤ Subgroup.zpowers (r 0) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact Subgroup.mem_zpowers _
  have hmem : FreeGroup.of (0 : Fin 1) ∈ Subgroup.zpowers (r 0) := by
    apply hle
    unfold PresentsTrivial at hr
    rw [hr]
    exact Subgroup.mem_top _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  obtain ⟨k, hk⟩ := fin1_all_pow (r 0)
  rw [← hk, ← zpow_mul] at hm
  have h1 := phi_pow (k * m)
  rw [hm, phi_of, toAdd_ofAdd] at h1
  have hkm : k * m = 1 := h1.symm
  have hmk : m * k = 1 := by rw [mul_comm]; exact hkm
  have hu : IsUnit k := ⟨⟨k, m, hkm, hmk⟩, rfl⟩
  rcases Int.isUnit_iff.mp hu with rfl | rfl
  · have hr' : r = fun i => FreeGroup.of i := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [← hk, zpow_one]
    subst hr'
    exact Relation.ReflTransGen.refl
  · have h0 : r 0 = (FreeGroup.of (0 : Fin 1))⁻¹ := by
      rw [← hk, zpow_neg_one]
    apply Relation.ReflTransGen.single
    refine Or.inl ⟨0, ?_⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [h0]

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  refine ⟨n, ?_, r, hr, hn⟩
  rcases n with _ | _ | n
  · exact absurd (rank0_ac r) hn
  · exact absurd (rank1_ac r hr) hn
  · omega

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, _, r, hr, hn⟩
  exact ⟨n, r, hr, hn⟩
