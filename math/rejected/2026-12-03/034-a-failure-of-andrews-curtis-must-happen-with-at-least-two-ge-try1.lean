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
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i)

-- @@ Proof
lemma reach_zero (r : Fin 0 → FreeGroup (Fin 0)) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have h : r = fun i => FreeGroup.of i := funext (fun i => Fin.elim0 i)
  subst h
  exact Relation.ReflTransGen.refl

def phi1 : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

def psi1 : Multiplicative ℤ →* FreeGroup (Fin 1) :=
  zpowersHom (FreeGroup (Fin 1)) (FreeGroup.of 0)

lemma psi1_apply (k : Multiplicative ℤ) :
    psi1 k = FreeGroup.of 0 ^ (Multiplicative.toAdd k) := by
  first
  | rfl
  | simp [psi1, zpowersHom_apply]
  | simp [psi1]

lemma phi1_of (a : Fin 1) : phi1 (FreeGroup.of a) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [phi1]

lemma psi_phi : psi1.comp phi1 = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  simp [psi1_apply, phi1_of]

lemma fin1_eq (g : FreeGroup (Fin 1)) :
    g = FreeGroup.of 0 ^ Multiplicative.toAdd (phi1 g) := by
  have h := congrArg (fun f : FreeGroup (Fin 1) →* FreeGroup (Fin 1) => f g) psi_phi
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, psi1_apply] at h
  exact h.symm

lemma fin1_comm (a b : FreeGroup (Fin 1)) : a * b = b * a := by
  rw [fin1_eq a, fin1_eq b]
  exact (Commute.zpow_zpow_self _ _ _).eq

lemma reach_one (r : Fin 1 → FreeGroup (Fin 1))
    (hr : Subgroup.normalClosure (Set.range r) = ⊤) :
    Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := by
  have hsub : Set.range r ⊆ (Subgroup.zpowers (r 0) : Set (FreeGroup (Fin 1))) := by
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact Subgroup.mem_zpowers _
  haveI hN : (Subgroup.zpowers (r 0)).Normal :=
    ⟨fun a ha g => by rw [fin1_comm g a, mul_inv_cancel_right]; exact ha⟩
  have hmem : FreeGroup.of (0 : Fin 1) ∈ Subgroup.normalClosure (Set.range r) := by
    rw [hr]; exact Subgroup.mem_top _
  have hx : FreeGroup.of (0 : Fin 1) ∈ Subgroup.zpowers (r 0) :=
    Subgroup.normalClosure_le_normal hsub hmem
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h1 : Multiplicative.toAdd (phi1 (r 0)) * m = 1 := by
    have h2 : phi1 (r 0 ^ m) = phi1 (FreeGroup.of 0) := by rw [hm]
    rw [map_zpow, phi1_of] at h2
    have h3 := congrArg Multiplicative.toAdd h2
    change m • Multiplicative.toAdd (phi1 (r 0)) = (1 : ℤ) at h3
    rw [zsmul_eq_mul] at h3
    rw [mul_comm]; exact h3
  have hw := fin1_eq (r 0)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
  · rw [h, zpow_one] at hw
    have hr' : r = fun i => FreeGroup.of i := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact hw
    subst hr'
    exact Relation.ReflTransGen.refl
  · rw [h, zpow_neg, zpow_one] at hw
    apply Relation.ReflTransGen.single
    refine Or.inl ⟨0, ?_⟩
    funext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [hw]

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  match n, r, hr, hn with
  | 0, r, _, hn => exact absurd (reach_zero r) hn
  | 1, r, hr, hn => exact absurd (reach_one r hr) hn
  | n + 2, r, hr, hn => exact ⟨n + 2, by omega, r, hr, hn⟩

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, _, r, hr, hn⟩
  exact ⟨n, r, hr, hn⟩
