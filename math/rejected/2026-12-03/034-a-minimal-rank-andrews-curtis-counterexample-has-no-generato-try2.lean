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
  ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) ∧
    (∀ m < n, ∀ t : Fin m → FreeGroup (Fin m), PresentsTrivial t →
      Relation.ReflTransGen ACStep t (fun i => FreeGroup.of i)) ∧
    ∀ s : Fin n → FreeGroup (Fin n), Relation.ReflTransGen ACStep r s →
      ∀ i j : Fin n, s i ≠ FreeGroup.of j

-- @@ Proof
lemma upd_self {n : ℕ} (f : Fin n → FreeGroup (Fin n)) (a : Fin n) (v : FreeGroup (Fin n)) :
    Function.update f a v a = v := by
  simp

lemma upd_ne {n : ℕ} {f : Fin n → FreeGroup (Fin n)} {a x : Fin n} {v : FreeGroup (Fin n)}
    (h : x ≠ a) : Function.update f a v x = f x := by
  rw [Function.update_apply, if_neg h]

lemma inv_step {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i : Fin n) :
    ACStep r (Function.update r i (r i)⁻¹) := Or.inl ⟨i, rfl⟩

lemma conj_step {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i : Fin n) (g : FreeGroup (Fin n)) :
    ACStep r (Function.update r i (g * r i * g⁻¹)) := Or.inr (Or.inr (Or.inl ⟨i, g, rfl⟩))

lemma ac_mem_of_step {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) (k : Fin n) :
    r k ∈ Subgroup.normalClosure (Set.range s) := by
  have hs : ∀ x, s x ∈ Subgroup.normalClosure (Set.range s) :=
    fun x => Subgroup.subset_normalClosure ⟨x, rfl⟩
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · by_cases hk : k = i
    · have h1 := inv_mem (hs i)
      rw [upd_self, inv_inv] at h1
      rw [hk]; exact h1
    · have h1 := hs k
      rw [upd_ne hk] at h1
      exact h1
  · by_cases hk : k = i
    · have h1 := hs i
      have h2 := hs j
      rw [upd_self] at h1
      rw [upd_ne (Ne.symm hij)] at h2
      have h3 := mul_mem h1 (inv_mem h2)
      rw [mul_inv_cancel_right] at h3
      rw [hk]; exact h3
    · have h1 := hs k
      rw [upd_ne hk] at h1
      exact h1
  · by_cases hk : k = i
    · have h1 := hs i
      rw [upd_self] at h1
      have hN : (Subgroup.normalClosure
          (Set.range (Function.update r i (g * r i * g⁻¹)))).Normal := inferInstance
      have h3 := hN.conj_mem _ h1 g⁻¹
      have e : g⁻¹ * (g * r i * g⁻¹) * g⁻¹⁻¹ = r i := by group
      rw [e] at h3
      rw [hk]; exact h3
    · have h1 := hs k
      rw [upd_ne hk] at h1
      exact h1
  · have h1 := hs (Equiv.swap i j k)
    rw [Function.comp_apply, Equiv.swap_apply_self] at h1
    exact h1

lemma presentsTrivial_of_step {n : ℕ} {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s)
    (hr : PresentsTrivial r) : PresentsTrivial s := by
  unfold PresentsTrivial at *
  rw [eq_top_iff, ← hr]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨k, rfl⟩
  exact ac_mem_of_step h k

lemma presentsTrivial_of_reach {n : ℕ} {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep r s) (hr : PresentsTrivial r) : PresentsTrivial s := by
  induction h with
  | refl => exact hr
  | tail _ hst ih => exact presentsTrivial_of_step hst ih

def MultOK {n : ℕ} (k j : Fin n) (w : FreeGroup (Fin n)) : Prop :=
  ∀ r : Fin n → FreeGroup (Fin n), r j = FreeGroup.of j →
    Relation.ReflTransGen ACStep r (Function.update r k (r k * w))

lemma ms_one {n : ℕ} {k j : Fin n} : MultOK k j 1 := by
  intro r _
  have e : Function.update r k (r k * 1) = r := by simp
  rw [e]
  all_goals exact Relation.ReflTransGen.refl

lemma ms_of {n : ℕ} {k j : Fin n} (hkj : k ≠ j) : MultOK k j (FreeGroup.of j) := by
  intro r hr
  apply Relation.ReflTransGen.single
  refine Or.inr (Or.inl ⟨k, j, hkj, ?_⟩)
  rw [hr]

lemma ms_mul {n : ℕ} {k j : Fin n} (hkj : k ≠ j) {a b : FreeGroup (Fin n)}
    (ha : MultOK k j a) (hb : MultOK k j b) : MultOK k j (a * b) := by
  intro r hr
  have hr1 : (Function.update r k (r k * a)) j = FreeGroup.of j := by
    rw [upd_ne (Ne.symm hkj)]; exact hr
  have h2 := hb _ hr1
  rw [Function.update_idem, upd_self, mul_assoc] at h2
  exact (ha r hr).trans h2

lemma ms_conj {n : ℕ} {k j : Fin n} (hkj : k ≠ j) {w : FreeGroup (Fin n)}
    (c : FreeGroup (Fin n)) (hw : MultOK k j w) : MultOK k j (c * w * c⁻¹) := by
  intro r hr
  have hr1 : (Function.update r k (c⁻¹ * r k * c⁻¹⁻¹)) j = FreeGroup.of j := by
    rw [upd_ne (Ne.symm hkj)]; exact hr
  refine (Relation.ReflTransGen.single (conj_step r k c⁻¹)).trans ((hw _ hr1).trans ?_)
  simp only [Function.update_idem, upd_self]
  have e : Function.update r k (r k * (c * w * c⁻¹)) =
      Function.update (Function.update r k (c⁻¹ * r k * c⁻¹⁻¹ * w)) k
        (c * (Function.update r k (c⁻¹ * r k * c⁻¹⁻¹ * w)) k * c⁻¹) := by
    rw [Function.update_idem, upd_self]
    exact congrArg (Function.update r k) (by group)
  rw [e]
  exact Relation.ReflTransGen.single (conj_step _ _ _)

lemma ms_inv {n : ℕ} {k j : Fin n} (hkj : k ≠ j) {w : FreeGroup (Fin n)}
    (hw : MultOK k j w) : MultOK k j w⁻¹ := by
  intro r hr
  have hr1 : (Function.update r k (r k)⁻¹) j = FreeGroup.of j := by
    rw [upd_ne (Ne.symm hkj)]; exact hr
  refine (Relation.ReflTransGen.single (inv_step r k)).trans ((hw _ hr1).trans ?_)
  simp only [Function.update_idem, upd_self]
  refine (Relation.ReflTransGen.single (inv_step _ k)).trans ?_
  simp only [Function.update_idem, upd_self, mul_inv_rev, inv_inv]
  have e : Function.update r k (r k * w⁻¹) =
      Function.update (Function.update r k (w⁻¹ * r k)) k
        (r k * (Function.update r k (w⁻¹ * r k)) k * (r k)⁻¹) := by
    rw [Function.update_idem, upd_self]
    exact congrArg (Function.update r k) (by group)
  rw [e]
  exact Relation.ReflTransGen.single (conj_step _ _ _)

def killGen {n : ℕ} (j : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (fun x => if x = j then 1 else FreeGroup.of x)

lemma killGen_of {n : ℕ} (j x : Fin n) :
    killGen j (FreeGroup.of x) = if x = j then 1 else FreeGroup.of x := by
  simp [killGen]

lemma diff_of {n : ℕ} {k j : Fin n} (hkj : k ≠ j) (x : Fin n) :
    MultOK k j ((FreeGroup.of x)⁻¹ * killGen j (FreeGroup.of x)) := by
  rw [killGen_of]
  by_cases hx : x = j
  · rw [if_pos hx, mul_one, hx]
    exact ms_inv hkj (ms_of hkj)
  · rw [if_neg hx, inv_mul_cancel]
    exact ms_one

lemma diff_inv {n : ℕ} {k j : Fin n} (hkj : k ≠ j) {a : FreeGroup (Fin n)}
    (h : MultOK k j (a⁻¹ * killGen j a)) : MultOK k j ((a⁻¹)⁻¹ * killGen j a⁻¹) := by
  have e : (a⁻¹)⁻¹ * killGen j a⁻¹ = a * (a⁻¹ * killGen j a)⁻¹ * a⁻¹ := by
    rw [map_inv]; group
  rw [e]
  exact ms_conj hkj a (ms_inv hkj h)

lemma diff_mul {n : ℕ} {k j : Fin n} (hkj : k ≠ j) {a b : FreeGroup (Fin n)}
    (ha : MultOK k j (a⁻¹ * killGen j a)) (hb : MultOK k j (b⁻¹ * killGen j b)) :
    MultOK k j ((a * b)⁻¹ * killGen j (a * b)) := by
  have e : (a * b)⁻¹ * killGen j (a * b) =
      (b⁻¹ * (a⁻¹ * killGen j a) * b⁻¹⁻¹) * (b⁻¹ * killGen j b) := by
    rw [map_mul]; group
  rw [e]
  exact ms_mul hkj (ms_conj hkj b⁻¹ ha) hb

lemma diff_mem {n : ℕ} {k j : Fin n} (hkj : k ≠ j) (w : FreeGroup (Fin n)) :
    MultOK k j (w⁻¹ * killGen j w) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · rw [inv_one, map_one, mul_one]; exact ms_one
  · intro x
    exact diff_of hkj x
  · intro x hx
    exact diff_inv hkj hx
  · intro a b ha hb
    exact diff_mul hkj ha hb

lemma sweep {n : ℕ} (s : Fin n → FreeGroup (Fin n)) (j : Fin n) (hj : s j = FreeGroup.of j)
    (S : Finset (Fin n)) :
    Relation.ReflTransGen ACStep s
      (fun x => if x ∈ S ∧ x ≠ j then killGen j (s x) else s x) := by
  refine Finset.induction_on S ?_ ?_
  · have e : (fun x => if x ∈ (∅ : Finset (Fin n)) ∧ x ≠ j then killGen j (s x) else s x)
        = s := by
      funext x; simp
    rw [e]
    all_goals exact Relation.ReflTransGen.refl
  · intro a S ha ih
    by_cases haj : a = j
    · have e : (fun x => if x ∈ insert a S ∧ x ≠ j then killGen j (s x) else s x) =
          (fun x => if x ∈ S ∧ x ≠ j then killGen j (s x) else s x) := by
        funext x
        by_cases hx : x = j
        · rw [hx]; simp
        · have hxa : x ≠ a := by
            intro h; exact hx (h.trans haj)
          simp [Finset.mem_insert, hx, hxa]
      rw [e]; exact ih
    · have hjS : (fun x => if x ∈ S ∧ x ≠ j then killGen j (s x) else s x) j
          = FreeGroup.of j := by simp [hj]
      have e : Function.update (fun x => if x ∈ S ∧ x ≠ j then killGen j (s x) else s x) a
            ((fun x => if x ∈ S ∧ x ≠ j then killGen j (s x) else s x) a *
              ((s a)⁻¹ * killGen j (s a))) =
          (fun x => if x ∈ insert a S ∧ x ≠ j then killGen j (s x) else s x) := by
        funext x
        by_cases hxa : x = a
        · rw [hxa]; simp [ha, haj]
        · simp [Function.update_apply, hxa, Finset.mem_insert]
      refine ih.trans ?_
      rw [← e]
      exact diff_mem haj (s a) (fun x => if x ∈ S ∧ x ≠ j then killGen j (s x) else s x) hjS

lemma sa_inj {m : ℕ} (j : Fin (m+1)) : Function.Injective j.succAbove := by
  first
  | exact Fin.succAbove_right_injective
  | exact fun a b h => Fin.succAbove_right_inj.mp h

lemma sa_ne {m : ℕ} (j : Fin (m+1)) (a : Fin m) : j.succAbove a ≠ j := by
  first
  | exact Fin.succAbove_ne j a
  | exact Fin.succAbove_ne _ _
  | simp

lemma cases_sa {m : ℕ} (j x : Fin (m+1)) (hx : x ≠ j) : ∃ k, j.succAbove k = x := by
  first
  | exact Fin.exists_succAbove_eq hx
  | exact Fin.exists_succAbove_eq_iff.mpr hx

lemma swap_sa {m : ℕ} (j : Fin (m+1)) (a b k : Fin m) :
    Equiv.swap (j.succAbove a) (j.succAbove b) (j.succAbove k) =
      j.succAbove (Equiv.swap a b k) := by
  first
  | exact (sa_inj j).swap_apply a b k
  | (simp only [Equiv.swap_apply_def, (sa_inj j).eq_iff]; split_ifs <;> rfl)

def piJ {m : ℕ} (j : Fin (m+1)) : FreeGroup (Fin (m+1)) →* FreeGroup (Fin m) :=
  FreeGroup.lift (Fin.insertNth (α := fun _ => FreeGroup (Fin m)) j 1 FreeGroup.of)

def iotaJ {m : ℕ} (j : Fin (m+1)) : FreeGroup (Fin m) →* FreeGroup (Fin (m+1)) :=
  FreeGroup.map j.succAbove

lemma piJ_of_self {m : ℕ} (j : Fin (m+1)) : piJ j (FreeGroup.of j) = 1 := by
  simp [piJ]

lemma piJ_of_sa {m : ℕ} (j : Fin (m+1)) (k : Fin m) :
    piJ j (FreeGroup.of (j.succAbove k)) = FreeGroup.of k := by
  simp [piJ]

lemma iotaJ_of {m : ℕ} (j : Fin (m+1)) (k : Fin m) :
    iotaJ j (FreeGroup.of k) = FreeGroup.of (j.succAbove k) := by
  simp [iotaJ]

lemma iota_pi {m : ℕ} (j : Fin (m+1)) (w : FreeGroup (Fin (m+1))) :
    iotaJ j (piJ j w) = killGen j w := by
  have h : (iotaJ j).comp (piJ j) = killGen j := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, killGen_of]
    by_cases hx : x = j
    · rw [if_pos hx, hx, piJ_of_self, map_one]
    · obtain ⟨k, rfl⟩ := cases_sa j x hx
      rw [if_neg hx, piJ_of_sa, iotaJ_of]
  exact DFunLike.congr_fun h w

lemma pi_iota {m : ℕ} (j : Fin (m+1)) (w : FreeGroup (Fin m)) :
    piJ j (iotaJ j w) = w := by
  have h : (piJ j).comp (iotaJ j) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro k
    rw [MonoidHom.comp_apply, iotaJ_of, piJ_of_sa, MonoidHom.id_apply]
  exact DFunLike.congr_fun h w

def projT {m : ℕ} (j : Fin (m+1)) (s : Fin (m+1) → FreeGroup (Fin (m+1))) :
    Fin m → FreeGroup (Fin m) :=
  fun k => piJ j (s (j.succAbove k))

lemma pt_proj {m : ℕ} (s : Fin (m+1) → FreeGroup (Fin (m+1))) (hs : PresentsTrivial s)
    (j : Fin (m+1)) (hj : s j = FreeGroup.of j) : PresentsTrivial (projT j s) := by
  unfold PresentsTrivial at *
  have hle : Subgroup.normalClosure (Set.range s) ≤
      (Subgroup.normalClosure (Set.range (projT j s))).comap (piJ j) := by
    have : ((Subgroup.normalClosure (Set.range (projT j s))).comap (piJ j)).Normal := by
      first
      | infer_instance
      | exact Subgroup.Normal.comap inferInstance _
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    show piJ j (s x) ∈ Subgroup.normalClosure (Set.range (projT j s))
    by_cases hx : x = j
    · rw [hx, hj, piJ_of_self]; exact one_mem _
    · obtain ⟨k, rfl⟩ := cases_sa j x hx
      exact Subgroup.subset_normalClosure ⟨k, rfl⟩
  rw [hs] at hle
  rw [eq_top_iff]
  intro w _
  have h1 : piJ j (iotaJ j w) ∈ Subgroup.normalClosure (Set.range (projT j s)) :=
    hle (Subgroup.mem_top (iotaJ j w))
  rw [pi_iota] at h1
  exact h1

def liftT {m : ℕ} (j : Fin (m+1)) (t : Fin m → FreeGroup (Fin m)) :
    Fin (m+1) → FreeGroup (Fin (m+1)) :=
  Fin.insertNth (α := fun _ => FreeGroup (Fin (m+1))) j (FreeGroup.of j)
    (fun k => iotaJ j (t k))

lemma liftT_same {m : ℕ} (j : Fin (m+1)) (t : Fin m → FreeGroup (Fin m)) :
    liftT j t j = FreeGroup.of j := by
  simp [liftT]

lemma liftT_sa {m : ℕ} (j : Fin (m+1)) (t : Fin m → FreeGroup (Fin m)) (k : Fin m) :
    liftT j t (j.succAbove k) = iotaJ j (t k) := by
  simp [liftT]

lemma liftT_update {m : ℕ} (j : Fin (m+1)) (t : Fin m → FreeGroup (Fin m)) (a : Fin m)
    (v : FreeGroup (Fin m)) :
    liftT j (Function.update t a v) =
      Function.update (liftT j t) (j.succAbove a) (iotaJ j v) := by
  funext x
  by_cases hx : x = j
  · rw [hx, liftT_same, Function.update_apply, if_neg (sa_ne j a).symm, liftT_same]
  · obtain ⟨k, rfl⟩ := cases_sa j x hx
    by_cases hka : k = a
    · rw [hka]; simp [liftT_sa]
    · simp [Function.update_apply, hka, liftT_sa, (sa_inj j).eq_iff]

lemma liftT_swap {m : ℕ} (j : Fin (m+1)) (t : Fin m → FreeGroup (Fin m)) (a b : Fin m) :
    liftT j (t ∘ Equiv.swap a b) =
      liftT j t ∘ Equiv.swap (j.succAbove a) (j.succAbove b) := by
  funext x
  by_cases hx : x = j
  · rw [hx, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (sa_ne j a).symm (sa_ne j b).symm, liftT_same, liftT_same]
  · obtain ⟨k, rfl⟩ := cases_sa j x hx
    rw [Function.comp_apply, swap_sa]
    simp [liftT_sa]

lemma liftT_step {m : ℕ} (j : Fin (m+1)) {t t' : Fin m → FreeGroup (Fin m)}
    (h : ACStep t t') : ACStep (liftT j t) (liftT j t') := by
  rcases h with ⟨i, rfl⟩ | ⟨i, i', hii, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, i', rfl⟩
  · refine Or.inl ⟨j.succAbove i, ?_⟩
    rw [liftT_update, liftT_sa, map_inv]
  · refine Or.inr (Or.inl ⟨j.succAbove i, j.succAbove i',
      fun h => hii (sa_inj j h), ?_⟩)
    rw [liftT_update, liftT_sa, liftT_sa, map_mul]
  · refine Or.inr (Or.inr (Or.inl ⟨j.succAbove i, iotaJ j g, ?_⟩))
    rw [liftT_update, liftT_sa]
    simp
  · exact Or.inr (Or.inr (Or.inr ⟨j.succAbove i, j.succAbove i', liftT_swap j t i i'⟩))

lemma liftT_reach {m : ℕ} (j : Fin (m+1)) {t t' : Fin m → FreeGroup (Fin m)}
    (h : Relation.ReflTransGen ACStep t t') :
    Relation.ReflTransGen ACStep (liftT j t) (liftT j t') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (liftT_step j hst)

lemma reduce {m : ℕ}
    (hm : ∀ t : Fin m → FreeGroup (Fin m), PresentsTrivial t →
      Relation.ReflTransGen ACStep t (fun k => FreeGroup.of k))
    (s : Fin (m+1) → FreeGroup (Fin (m+1))) (hs : PresentsTrivial s) (j : Fin (m+1))
    (hj : s j = FreeGroup.of j) :
    Relation.ReflTransGen ACStep s (fun x => FreeGroup.of x) := by
  have e1 : (fun x => if x ∈ (Finset.univ : Finset (Fin (m+1))) ∧ x ≠ j
      then killGen j (s x) else s x) = liftT j (projT j s) := by
    funext x
    by_cases hx : x = j
    · rw [hx, liftT_same]; simp [hj]
    · obtain ⟨k, rfl⟩ := cases_sa j x hx
      simp [liftT_sa, projT, iota_pi, sa_ne j k]
  have e2 : liftT j (fun k => FreeGroup.of k) = fun x => FreeGroup.of x := by
    funext x
    by_cases hx : x = j
    · rw [hx, liftT_same]
    · obtain ⟨k, rfl⟩ := cases_sa j x hx
      simp [liftT_sa, iotaJ_of]
  have h1 : Relation.ReflTransGen ACStep s (liftT j (projT j s)) := by
    rw [← e1]; exact sweep s j hj Finset.univ
  refine h1.trans ?_
  rw [← e2]
  exact liftT_reach j (hm _ (pt_proj s hs j hj))

lemma reduce_any (n : ℕ)
    (hmin : ∀ k < n, ¬ ∃ r : Fin k → FreeGroup (Fin k),
      PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i))
    (s : Fin n → FreeGroup (Fin n)) (hs : PresentsTrivial s) (i j : Fin n)
    (hij : s i = FreeGroup.of j) :
    Relation.ReflTransGen ACStep s (fun x => FreeGroup.of x) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hm : ∀ t : Fin m → FreeGroup (Fin m), PresentsTrivial t →
        Relation.ReflTransGen ACStep t (fun k => FreeGroup.of k) := by
      intro t ht
      by_contra hc
      exact hmin m (Nat.lt_succ_self m) ⟨t, ht, hc⟩
    have step : ACStep s (s ∘ Equiv.swap i j) := Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))
    have hs' := presentsTrivial_of_step step hs
    have hj : (s ∘ Equiv.swap i j) j = FreeGroup.of j := by
      rw [Function.comp_apply, Equiv.swap_apply_right]; exact hij
    exact (Relation.ReflTransGen.single step).trans (reduce hm _ hs' j hj)

theorem main : Hypothesis → Result := by
  intro h
  classical
  have h' : ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
      PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) := h
  obtain ⟨r, hr, hnr⟩ := Nat.find_spec h'
  have hmin : ∀ k < Nat.find h', ¬ ∃ r : Fin k → FreeGroup (Fin k),
      PresentsTrivial r ∧ ¬ Relation.ReflTransGen ACStep r (fun i => FreeGroup.of i) :=
    fun k hk => Nat.find_min h' hk
  refine ⟨Nat.find h', r, hr, hnr, ?_, ?_⟩
  · intro k hk t ht
    by_contra hc
    exact hmin k hk ⟨t, ht, hc⟩
  · intro s hrs i j hij
    exact hnr (hrs.trans (reduce_any _ hmin s (presentsTrivial_of_reach hrs hr) i j hij))

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, r, hr, hnr, -, -⟩
  exact ⟨n, r, hr, hnr⟩
