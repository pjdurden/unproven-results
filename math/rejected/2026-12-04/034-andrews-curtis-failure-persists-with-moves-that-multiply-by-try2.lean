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
/-- Strengthened Andrews–Curtis moves: invert a relator, multiply a relator on the right by any
element of the normal closure of the *other* relators, conjugate a relator, or swap two. -/
def StrongStep {n : ℕ} (r s : Fin n → FreeGroup (Fin n)) : Prop :=
  (∃ i, s = Function.update r i (r i)⁻¹) ∨
  (∃ i, ∃ w ∈ Subgroup.normalClosure (r '' {j | j ≠ i}), s = Function.update r i (r i * w)) ∨
  (∃ i, ∃ g : FreeGroup (Fin n), s = Function.update r i (g * r i * g⁻¹)) ∨
  (∃ i j, s = r ∘ Equiv.swap i j)

/-- Some balanced presentation of the trivial group is not connected to the trivial
presentation by any zigzag of strengthened AC moves (each usable forwards or backwards). -/
def Result : Prop :=
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧
    ¬ Relation.ReflTransGen (fun a b => StrongStep a b ∨ StrongStep b a) r
        (fun i => FreeGroup.of i)

-- @@ Proof
lemma rev_mul {n : ℕ} (a : Fin n → FreeGroup (Fin n)) (i j : Fin n) (hij : i ≠ j) :
    Relation.ReflTransGen ACStep (Function.update a i (a i * a j)) a := by
  set b := Function.update a i (a i * a j) with hb
  set c1 := Function.update b j (b j)⁻¹ with hc1
  set c2 := Function.update c1 i (c1 i * c1 j) with hc2
  have h1 : ACStep b c1 := Or.inl ⟨j, rfl⟩
  have h2 : ACStep c1 c2 := Or.inr (Or.inl ⟨i, j, hij, rfl⟩)
  have h3 : ACStep c2 (Function.update c2 j (c2 j)⁻¹) := Or.inl ⟨j, rfl⟩
  have e : Function.update c2 j (c2 j)⁻¹ = a := by
    funext k
    rw [hc2, hc1, hb]
    by_cases hkj : k = j
    · simp [Function.update_apply, hkj, hij, hij.symm]
    · by_cases hki : k = i
      · simp [Function.update_apply, hkj, hki, hij, hij.symm]
      · simp [Function.update_apply, hkj, hki]
  have key := ((Relation.ReflTransGen.single h1).tail h2).tail h3
  rwa [e] at key

lemma step_rev {n : ℕ} {a b : Fin n → FreeGroup (Fin n)} (h : ACStep a b) :
    Relation.ReflTransGen ACStep b a := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · apply Relation.ReflTransGen.single
    refine Or.inl ⟨i, ?_⟩
    funext k
    by_cases hk : k = i <;> simp [Function.update_apply, hk]
  · exact rev_mul a i j hij
  · apply Relation.ReflTransGen.single
    refine Or.inr (Or.inr (Or.inl ⟨i, g⁻¹, ?_⟩))
    funext k
    by_cases hk : k = i <;> simp [Function.update_apply, hk, mul_assoc]
  · apply Relation.ReflTransGen.single
    refine Or.inr (Or.inr (Or.inr ⟨i, j, ?_⟩))
    funext k
    simp

lemma rtg_symm {n : ℕ} {a b : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep a b) : Relation.ReflTransGen ACStep b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact (step_rev hst).trans ih

lemma conj_mul {n : ℕ} (t : Fin n → FreeGroup (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (g : FreeGroup (Fin n)) :
    Relation.ReflTransGen ACStep t (Function.update t i (t i * (g * t j * g⁻¹))) := by
  set c1 := Function.update t j (g * t j * g⁻¹) with hc1
  set c2 := Function.update c1 i (c1 i * c1 j) with hc2
  have h1 : ACStep t c1 := Or.inr (Or.inr (Or.inl ⟨j, g, rfl⟩))
  have h2 : ACStep c1 c2 := Or.inr (Or.inl ⟨i, j, hij, rfl⟩)
  have h3 : ACStep c2 (Function.update c2 j (g⁻¹ * c2 j * g⁻¹⁻¹)) :=
    Or.inr (Or.inr (Or.inl ⟨j, g⁻¹, rfl⟩))
  have e : Function.update c2 j (g⁻¹ * c2 j * g⁻¹⁻¹)
      = Function.update t i (t i * (g * t j * g⁻¹)) := by
    funext k
    rw [hc2, hc1]
    by_cases hkj : k = j
    · simp [Function.update_apply, hkj, hij, hij.symm, mul_assoc]
    · by_cases hki : k = i
      · simp [Function.update_apply, hkj, hki, hij, hij.symm, mul_assoc]
      · simp [Function.update_apply, hkj, hki]
  have key := ((Relation.ReflTransGen.single h1).tail h2).tail h3
  rwa [e] at key

lemma mul_closure {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i : Fin n) (w : FreeGroup (Fin n))
    (hw : w ∈ Subgroup.normalClosure (r '' {j | j ≠ i})) :
    ∀ t : Fin n → FreeGroup (Fin n), (∀ j, j ≠ i → t j = r j) →
      Relation.ReflTransGen ACStep t (Function.update t i (t i * w)) := by
  have hw' : w ∈ Subgroup.closure (Group.conjugatesOfSet (r '' {j | j ≠ i})) := hw
  clear hw
  induction hw' using Subgroup.closure_induction with
  | mem x hx =>
    intro t ht
    obtain ⟨a, ⟨j, hj, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    have hj' : j ≠ i := hj
    rw [← ht j hj']
    exact conj_mul t i j (fun h => hj' h.symm) c
  | one =>
    intro t _
    rw [mul_one, Function.update_eq_self]
  | mul x y _ _ ihx ihy =>
    intro t ht
    have h1 := ihx t ht
    have ht' : ∀ j, j ≠ i → (Function.update t i (t i * x)) j = r j := by
      intro j hj
      simp [Function.update_apply, hj, ht j hj]
    have h2 := ihy _ ht'
    have e : Function.update (Function.update t i (t i * x)) i
        ((Function.update t i (t i * x)) i * y) = Function.update t i (t i * (x * y)) := by
      simp [mul_assoc]
    rw [e] at h2
    exact h1.trans h2
  | inv x _ ihx =>
    intro t ht
    have hs : ∀ j, j ≠ i → (Function.update t i (t i * x⁻¹)) j = r j := by
      intro j hj
      simp [Function.update_apply, hj, ht j hj]
    have h := ihx _ hs
    have e : Function.update (Function.update t i (t i * x⁻¹)) i
        ((Function.update t i (t i * x⁻¹)) i * x) = t := by
      simp
    rw [e] at h
    exact rtg_symm h

lemma strong_to {n : ℕ} {a b : Fin n → FreeGroup (Fin n)} (h : StrongStep a b) :
    Relation.ReflTransGen ACStep a b := by
  rcases h with ⟨i, rfl⟩ | ⟨i, w, hw, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · exact Relation.ReflTransGen.single (Or.inl ⟨i, rfl⟩)
  · exact mul_closure a i w hw a (fun _ _ => rfl)
  · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨i, g, rfl⟩)))
  · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩)))

lemma zig_to {n : ℕ} {a b : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen (fun a b => StrongStep a b ∨ StrongStep b a) a b) :
    Relation.ReflTransGen ACStep a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    rcases hst with h | h
    · exact ih.trans (strong_to h)
    · exact ih.trans (rtg_symm (strong_to h))

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hn⟩
  exact ⟨n, r, hr, fun h => hn (zig_to h)⟩

lemma ac_strong {n : ℕ} {a b : Fin n → FreeGroup (Fin n)} (h : ACStep a b) :
    StrongStep a b := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨i, a j,
      Subgroup.subset_normalClosure
        (Set.mem_image_of_mem a (show j ∈ {k | k ≠ i} from fun h => hij h.symm)), rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, g, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))

lemma ac_zig {n : ℕ} {a b : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep a b) :
    Relation.ReflTransGen (fun a b => StrongStep a b ∨ StrongStep b a) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (Or.inl (ac_strong hst))

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, r, hr, hn⟩
  exact ⟨n, r, hr, fun h => hn (ac_zig h)⟩
