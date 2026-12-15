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
/-- The relators `s i` with `i ∈ I` amount to solving for the generators in `J`: there are
as many of them as elements of `J`, and for some words `w j` in the generators outside `J`
they have the same normal closure as the equations `x_j = w_j`, `j ∈ J`. -/
def Eliminates {n : ℕ} (s : Fin n → FreeGroup (Fin n)) (I J : Finset (Fin n)) : Prop :=
  I.card = J.card ∧ ∃ w : Fin n → FreeGroup (Fin n),
    (∀ j ∈ J, w j ∈ Subgroup.closure
      {g : FreeGroup (Fin n) | ∃ k, k ∉ J ∧ g = FreeGroup.of k}) ∧
    Subgroup.normalClosure (s '' (I : Set (Fin n))) =
      Subgroup.normalClosure
        {g : FreeGroup (Fin n) | ∃ j, j ∈ J ∧ g = (w j)⁻¹ * FreeGroup.of j}

/-- Some balanced presentation of the trivial group on at least two generators is such that,
after any Andrews-Curtis moves, no nonempty proper block of relators eliminates
equally many generators. -/
def Result : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ ∃ r : Fin n → FreeGroup (Fin n), PresentsTrivial r ∧
    ∀ s : Fin n → FreeGroup (Fin n), Relation.ReflTransGen ACStep r s →
      ∀ I J : Finset (Fin n), J.Nonempty → J ≠ Finset.univ → ¬ Eliminates s I J

-- @@ Proof
/-- Andrews-Curtis moves on tuples in any group, indexed by any type. -/
def Move {ι G : Type} [DecidableEq ι] [Group G] (p q : ι → G) : Prop :=
  (∃ i, q = Function.update p i (p i)⁻¹) ∨
  (∃ i j, i ≠ j ∧ q = Function.update p i (p i * p j)) ∨
  (∃ i, ∃ g : G, q = Function.update p i (g * p i * g⁻¹)) ∨
  (∃ i j, q = p ∘ Equiv.swap i j)

abbrev Reach {ι G : Type} [DecidableEq ι] [Group G] (p q : ι → G) : Prop :=
  Relation.ReflTransGen Move p q

theorem reach_of_eq {ι G : Type} [DecidableEq ι] [Group G] {p q : ι → G} (h : p = q) :
    Reach p q := by
  subst h
  exact Relation.ReflTransGen.refl

theorem reach_inv {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) (a : G) :
    Reach (Function.update p i a) (Function.update p i a⁻¹) :=
  Relation.ReflTransGen.single (Or.inl ⟨i, by simp⟩)

theorem reach_conj {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) (a g : G) :
    Reach (Function.update p i a) (Function.update p i (g * a * g⁻¹)) :=
  Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨i, g, by simp⟩)))

theorem reach_mul {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i k : ι) (h : k ≠ i)
    (a : G) : Reach (Function.update p i a) (Function.update p i (a * p k)) :=
  Relation.ReflTransGen.single (Or.inr (Or.inl ⟨i, k, h.symm, by simp [h]⟩))

/-- `c` and its inverse can be absorbed into entry `i`. -/
def Good {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) (c : G) : Prop :=
  ∀ a, Reach (Function.update p i a) (Function.update p i (a * c)) ∧
    Reach (Function.update p i a) (Function.update p i (a * c⁻¹))

theorem good_one {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) :
    Good p i 1 :=
  fun a => ⟨reach_of_eq (by simp), reach_of_eq (by simp)⟩

theorem good_mul {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) {c d : G}
    (hc : Good p i c) (hd : Good p i d) : Good p i (c * d) := by
  intro a
  constructor
  · have h := Relation.ReflTransGen.trans (hc a).1 (hd (a * c)).1
    have e : a * c * d = a * (c * d) := by group
    rwa [e] at h
  · have h := Relation.ReflTransGen.trans (hd a).2 (hc (a * d⁻¹)).2
    have e : a * d⁻¹ * c⁻¹ = a * (c * d)⁻¹ := by group
    rwa [e] at h

theorem good_inv {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) {c : G}
    (hc : Good p i c) : Good p i c⁻¹ := by
  intro a
  refine ⟨(hc a).2, ?_⟩
  have h := (hc a).1
  have e : a * c = a * c⁻¹⁻¹ := by group
  rwa [e] at h

theorem good_conj {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) {c : G}
    (hc : Good p i c) (g : G) : Good p i (g * c * g⁻¹) := by
  intro a
  constructor
  · have h := Relation.ReflTransGen.trans
      (Relation.ReflTransGen.trans (reach_conj p i a g⁻¹) (hc _).1) (reach_conj p i _ g)
    have e : g * (g⁻¹ * a * g⁻¹⁻¹ * c) * g⁻¹ = a * (g * c * g⁻¹) := by group
    rwa [e] at h
  · have h := Relation.ReflTransGen.trans
      (Relation.ReflTransGen.trans (reach_conj p i a g⁻¹) (hc _).2) (reach_conj p i _ g)
    have e : g * (g⁻¹ * a * g⁻¹⁻¹ * c⁻¹) * g⁻¹ = a * (g * c * g⁻¹)⁻¹ := by group
    rwa [e] at h

theorem good_gen {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i k : ι) (hk : k ≠ i) :
    Good p i (p k) := by
  intro a
  refine ⟨reach_mul p i k hk a, ?_⟩
  have h := Relation.ReflTransGen.trans
    (Relation.ReflTransGen.trans
      (Relation.ReflTransGen.trans (reach_inv p i a) (reach_mul p i k hk a⁻¹))
      (reach_conj p i _ (p k)))
    (reach_inv p i _)
  have e : (p k * (a⁻¹ * p k) * (p k)⁻¹)⁻¹ = a * (p k)⁻¹ := by group
  rwa [e] at h

/-- The absorbable elements form a subgroup. -/
def goodSub {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) : Subgroup G where
  carrier := {c | Good p i c}
  one_mem' := good_one p i
  mul_mem' := fun hc hd => good_mul p i hc hd
  inv_mem' := fun hc => good_inv p i hc

theorem goodSub_normal {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) :
    (goodSub p i).Normal :=
  ⟨fun _ hc g => good_conj p i hc g⟩

theorem absorb {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (i : ι) (A : Set G)
    (hA : ∀ g ∈ A, ∃ k, k ≠ i ∧ p k = g) (c : G) (hc : c ∈ Subgroup.normalClosure A)
    (a : G) : Reach (Function.update p i a) (Function.update p i (a * c)) := by
  haveI := goodSub_normal p i
  have hle : Subgroup.normalClosure A ≤ goodSub p i := by
    apply Subgroup.normalClosure_le_normal
    intro g hg
    obtain ⟨k, hk, rfl⟩ := hA g hg
    exact good_gen p i k hk
  have h : Good p i c := hle hc
  exact (h a).1

theorem absorb_all {ι G : Type} [DecidableEq ι] [Group G] (p : ι → G) (A : Set G)
    (P : ι → Prop) (hA : ∀ g ∈ A, ∃ k, P k ∧ p k = g) (S : Finset ι) :
    ∀ q : ι → G, (∀ i, i ∉ S → q i = p i) →
      (∀ i, i ∈ S → ¬ P i ∧ (p i)⁻¹ * q i ∈ Subgroup.normalClosure A) → Reach p q := by
  refine Finset.induction_on S ?_ ?_
  · intro q h _
    exact reach_of_eq (funext fun i => (h i (by simp)).symm)
  · intro a S' ha ih q h1 h2
    have s1 : Reach p (Function.update q a (p a)) := by
      apply ih
      · intro i hi
        by_cases hia : i = a
        · rw [hia, Function.update_self]
        · rw [Function.update_of_ne hia]
          exact h1 i (by simp [hia, hi])
      · intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Function.update_of_ne hia]
        exact h2 i (Finset.mem_insert_of_mem hi)
    have hA' : ∀ g ∈ A, ∃ k, k ≠ a ∧ q k = g := by
      intro g hg
      obtain ⟨k, hk, e⟩ := hA g hg
      have hkS : k ∉ insert a S' := fun hm => (h2 k hm).1 hk
      refine ⟨k, fun h => hkS ?_, (h1 k hkS).trans e⟩
      rw [h]
      exact Finset.mem_insert_self a S'
    have s2 := absorb q a A hA' ((p a)⁻¹ * q a) (h2 a (Finset.mem_insert_self a S')).2 (p a)
    rw [mul_inv_cancel_left, Function.update_eq_self] at s2
    exact Relation.ReflTransGen.trans s1 s2

theorem map_update {ι κ G H : Type} [DecidableEq ι] [DecidableEq κ] [Group G] [Group H]
    (f : G →* H) (e : κ → ι) (he : Function.Injective e) (q : ι → G) (v : κ → H)
    (hv : ∀ k, f (q (e k)) = v k) (i : κ) (a : G) (b : H) (hab : f a = b) (k : κ) :
    f (Function.update q (e i) a (e k)) = Function.update v i b k := by
  by_cases hk : k = i
  · rw [hk, Function.update_self, Function.update_self, hab]
  · have hk' : e k ≠ e i := fun h => hk (he h)
    rw [Function.update_of_ne hk, Function.update_of_ne hk', hv]

/-- Moves on the images of some of the entries lift, leaving the other entries alone. -/
theorem lift_reach {ι κ G H : Type} [DecidableEq ι] [DecidableEq κ] [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (e : κ → ι) (he : Function.Injective e)
    (p : ι → G) {u v : κ → H} (h : Reach u v) (hu : ∀ k, f (p (e k)) = u k) :
    ∃ q : ι → G, Reach p q ∧ (∀ k, f (q (e k)) = v k) ∧
      ∀ i, (∀ k, e k ≠ i) → q i = p i := by
  induction h with
  | refl => exact ⟨p, Relation.ReflTransGen.refl, hu, fun _ _ => rfl⟩
  | @tail v w _ hm ih =>
    obtain ⟨q, hq, hv, hfix⟩ := ih
    rcases hm with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
    · refine ⟨Function.update q (e i) (q (e i))⁻¹,
        Relation.ReflTransGen.tail hq (Or.inl ⟨e i, rfl⟩),
        fun k => map_update f e he q v hv i _ _ (by rw [map_inv, hv]) k, ?_⟩
      intro x hx
      have hx' : x ≠ e i := fun h => hx i h.symm
      rw [Function.update_of_ne hx']
      exact hfix x hx
    · refine ⟨Function.update q (e i) (q (e i) * q (e j)),
        Relation.ReflTransGen.tail hq
          (Or.inr (Or.inl ⟨e i, e j, fun h => hij (he h), rfl⟩)),
        fun k => map_update f e he q v hv i _ _ (by rw [map_mul, hv, hv]) k, ?_⟩
      intro x hx
      have hx' : x ≠ e i := fun h => hx i h.symm
      rw [Function.update_of_ne hx']
      exact hfix x hx
    · obtain ⟨g', rfl⟩ := hf g
      refine ⟨Function.update q (e i) (g' * q (e i) * g'⁻¹),
        Relation.ReflTransGen.tail hq (Or.inr (Or.inr (Or.inl ⟨e i, g', rfl⟩))),
        fun k => map_update f e he q v hv i _ _
          (by rw [map_mul, map_mul, map_inv, hv]) k, ?_⟩
      intro x hx
      have hx' : x ≠ e i := fun h => hx i h.symm
      rw [Function.update_of_ne hx']
      exact hfix x hx
    · refine ⟨q ∘ Equiv.swap (e i) (e j),
        Relation.ReflTransGen.tail hq (Or.inr (Or.inr (Or.inr ⟨e i, e j, rfl⟩))), ?_, ?_⟩
      · intro k
        have hs : Equiv.swap (e i) (e j) (e k) = e (Equiv.swap i j k) := by
          simp only [Equiv.swap_apply_def, he.eq_iff]
          split_ifs <;> rfl
        show f (q (Equiv.swap (e i) (e j) (e k))) = v (Equiv.swap i j k)
        rw [hs, hv]
      · intro x hx
        have h1 : x ≠ e i := fun h => hx i h.symm
        have h2 : x ≠ e j := fun h => hx j h.symm
        show q (Equiv.swap (e i) (e j) x) = p x
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hfix x hx

theorem top_of {ι G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (p : ι → G)
    (hp : Subgroup.normalClosure (Set.range p) = ⊤) (N : Subgroup H) [N.Normal]
    (h : ∀ i, f (p i) ∈ N) : N = ⊤ := by
  have hle : Subgroup.normalClosure (Set.range p) ≤ N.comap f := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact h i
  rw [hp] at hle
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  exact hle (Subgroup.mem_top x)

theorem top_move {ι G : Type} [DecidableEq ι] [Group G] (p q : ι → G) (h : Move p q)
    (hp : Subgroup.normalClosure (Set.range p) = ⊤) :
    Subgroup.normalClosure (Set.range q) = ⊤ := by
  have hq : ∀ k, q k ∈ Subgroup.normalClosure (Set.range q) :=
    fun k => Subgroup.subset_normalClosure ⟨k, rfl⟩
  have off : ∀ i a, q = Function.update p i a → ∀ k, k ≠ i →
      p k ∈ Subgroup.normalClosure (Set.range q) := by
    intro i a e k hk
    have ek : q k = p k := by rw [e, Function.update_of_ne hk]
    rw [← ek]
    exact hq k
  have key : ∀ k, p k ∈ Subgroup.normalClosure (Set.range q) := by
    intro k
    rcases h with ⟨i, e⟩ | ⟨i, j, hij, e⟩ | ⟨i, g, e⟩ | ⟨i, j, e⟩
    · by_cases hk : k = i
      · have ei : q i = (p i)⁻¹ := by rw [e, Function.update_self]
        have h1 := hq i
        rw [ei] at h1
        rw [hk]
        exact inv_mem_iff.1 h1
      · exact off i _ e k hk
    · by_cases hk : k = i
      · have ei : q i = p i * p j := by rw [e, Function.update_self]
        have h1 := mul_mem (hq i) (inv_mem (off i _ e j hij.symm))
        rw [ei, mul_inv_cancel_right] at h1
        rw [hk]
        exact h1
      · exact off i _ e k hk
    · by_cases hk : k = i
      · have ei : q i = g * p i * g⁻¹ := by rw [e, Function.update_self]
        have h1 := (inferInstance :
          (Subgroup.normalClosure (Set.range q)).Normal).conj_mem _ (hq i) g⁻¹
        have e' : g⁻¹ * (g * p i * g⁻¹) * g⁻¹⁻¹ = p i := by group
        rw [ei, e'] at h1
        rw [hk]
        exact h1
      · exact off i _ e k hk
    · have ek : q (Equiv.swap i j k) = p k := by
        rw [e]
        simp
      rw [← ek]
      exact hq _
  exact top_of (MonoidHom.id G) (fun y => ⟨y, rfl⟩) p hp _ key

theorem top_reach {ι G : Type} [DecidableEq ι] [Group G] {p q : ι → G} (h : Reach p q)
    (hp : Subgroup.normalClosure (Set.range p) = ⊤) :
    Subgroup.normalClosure (Set.range q) = ⊤ := by
  induction h with
  | refl => exact hp
  | tail _ hm ih => exact top_move _ _ hm ih

/-- Reducibility in rank `m` transfers to arbitrary index types of size `m`. -/
theorem transport {m : ℕ}
    (H : ∀ r : Fin m → FreeGroup (Fin m), PresentsTrivial r →
      Reach r (fun i => FreeGroup.of i))
    {α β : Type} [DecidableEq α] (a : α ≃ Fin m) (e : α ≃ β) (p : α → FreeGroup β)
    (hp : Subgroup.normalClosure (Set.range p) = ⊤) :
    Reach p (fun i => FreeGroup.of (e i)) := by
  obtain ⟨f, hf0⟩ : ∃ f : FreeGroup β →* FreeGroup (Fin m),
      ∀ b, f (FreeGroup.of b) = FreeGroup.of (a (e.symm b)) :=
    ⟨FreeGroup.lift (fun b => FreeGroup.of (a (e.symm b))), fun b => by simp⟩
  obtain ⟨g, hg0⟩ : ∃ g : FreeGroup (Fin m) →* FreeGroup β,
      ∀ k, g (FreeGroup.of k) = FreeGroup.of (e (a.symm k)) :=
    ⟨FreeGroup.lift (fun k => FreeGroup.of (e (a.symm k))), fun k => by simp⟩
  have hgf : ∀ y, g (f y) = y := by
    intro y
    have h : g.comp f = MonoidHom.id _ := by
      ext b
      show g (f (FreeGroup.of b)) = FreeGroup.of b
      rw [hf0, hg0, a.symm_apply_apply, e.apply_symm_apply]
    exact DFunLike.congr_fun h y
  have hfg : ∀ y, f (g y) = y := by
    intro y
    have h : f.comp g = MonoidHom.id _ := by
      ext b
      show f (g (FreeGroup.of b)) = FreeGroup.of b
      rw [hg0, hf0, e.symm_apply_apply, a.apply_symm_apply]
    exact DFunLike.congr_fun h y
  have hf : Function.Surjective f := fun y => ⟨g y, hfg y⟩
  have hr : PresentsTrivial (fun k => f (p (a.symm k))) := by
    show Subgroup.normalClosure (Set.range (fun k => f (p (a.symm k)))) = ⊤
    refine top_of f hf p hp _ (fun i => Subgroup.subset_normalClosure ⟨a i, ?_⟩)
    show f (p (a.symm (a i))) = f (p i)
    rw [a.symm_apply_apply]
  obtain ⟨q, hq, hv, _⟩ := lift_reach f hf (fun k => a.symm k) a.symm.injective p
    (H _ hr) (fun _ => rfl)
  have hfin : q = fun i => FreeGroup.of (e i) := by
    funext i
    have h : f (q (a.symm (a i))) = FreeGroup.of (a i) := hv (a i)
    rw [a.symm_apply_apply] at h
    have h' := hgf (q i)
    rw [h, hg0, a.symm_apply_apply] at h'
    exact h'.symm
  rw [hfin] at hq
  exact hq

theorem use_min {n : ℕ}
    (H : ∀ m, m < n → ∀ r : Fin m → FreeGroup (Fin m), PresentsTrivial r →
      Reach r (fun i => FreeGroup.of i))
    (Q : Fin n → Prop) (x : Fin n) (hx : ¬ Q x) {Y : Type} (e : {i // Q i} ≃ Y)
    (p : {i // Q i} → FreeGroup Y) (hp : Subgroup.normalClosure (Set.range p) = ⊤) :
    Reach p (fun i => FreeGroup.of (e i)) := by
  haveI : DecidablePred Q := Classical.decPred Q
  have hlt : Fintype.card {i // Q i} < n :=
    calc Fintype.card {i // Q i} < Fintype.card (Fin n) := Fintype.card_subtype_lt hx
      _ = n := Fintype.card_fin n
  exact transport (H _ hlt) (Fintype.equivFin _) e p hp

/-- Kill the entries satisfying `P`, reduce the others in the quotient, lift, and absorb. -/
theorem step {ι G Y : Type} [Fintype ι] [DecidableEq ι] [Group G] (P : ι → Prop)
    (s : ι → G) (ρ : G →* FreeGroup Y) (σ : FreeGroup Y →* G)
    (hρσ : ∀ y, ρ (σ y) = y) (h1 : ∀ i, P i → ρ (s i) = 1)
    (h2 : ∀ g, g⁻¹ * σ (ρ g) ∈ Subgroup.normalClosure {g : G | ∃ i, P i ∧ s i = g})
    (hs : Subgroup.normalClosure (Set.range s) = ⊤) (e : {i // ¬ P i} → Y)
    (HY : ∀ p : {i // ¬ P i} → FreeGroup Y,
      Subgroup.normalClosure (Set.range p) = ⊤ → Reach p (fun i => FreeGroup.of (e i)))
    (t : ι → G) (t1 : ∀ i, P i → t i = s i)
    (t2 : ∀ i (h : ¬ P i), t i = σ (FreeGroup.of (e ⟨i, h⟩))) : Reach s t := by
  have hsurj : Function.Surjective ρ := fun y => ⟨σ y, hρσ y⟩
  have ht : Subgroup.normalClosure
      (Set.range (fun i : {i // ¬ P i} => ρ (s i.1))) = ⊤ := by
    refine top_of ρ hsurj s hs _ (fun i => ?_)
    by_cases h : P i
    · rw [h1 i h]
      exact one_mem _
    · exact Subgroup.subset_normalClosure ⟨⟨i, h⟩, rfl⟩
  obtain ⟨q, hq, hv, hfix⟩ := lift_reach ρ hsurj (fun i : {i // ¬ P i} => i.1)
    Subtype.val_injective s (HY _ ht) (fun _ => rfl)
  have hqP : ∀ i, P i → q i = s i := by
    intro i hi
    apply hfix i
    intro k hk
    have hk' : k.1 = i := hk
    apply k.2
    rw [hk']
    exact hi
  haveI : DecidablePred P := Classical.decPred P
  refine Relation.ReflTransGen.trans hq
    (absorb_all q {g : G | ∃ i, P i ∧ s i = g} P ?_
      (Finset.univ.filter (fun i => ¬ P i)) t ?_ ?_)
  · rintro g ⟨k, hk, rfl⟩
    exact ⟨k, hk, hqP k hk⟩
  · intro i hi
    have hPi : P i := by
      by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    rw [t1 i hPi, hqP i hPi]
  · intro i hi
    have hPi : ¬ P i := (Finset.mem_filter.1 hi).2
    refine ⟨hPi, ?_⟩
    have h := h2 (q i)
    have hv' : ρ (q i) = FreeGroup.of (e ⟨i, hPi⟩) := hv ⟨i, hPi⟩
    rw [hv', ← t2 i hPi] at h
    exact h

theorem congr_gen {X : Type} (N : Subgroup (FreeGroup X)) [N.Normal]
    (φ : FreeGroup X →* FreeGroup X)
    (h : ∀ k, (FreeGroup.of k)⁻¹ * φ (FreeGroup.of k) ∈ N) :
    ∀ g, g⁻¹ * φ g ∈ N := by
  have hc : (QuotientGroup.mk' N).comp φ = QuotientGroup.mk' N := by
    ext k
    have h3 : (QuotientGroup.mk (FreeGroup.of k) : FreeGroup X ⧸ N) =
        QuotientGroup.mk (φ (FreeGroup.of k)) := QuotientGroup.eq.2 (h k)
    exact h3.symm
  intro g
  have h3 : (QuotientGroup.mk g : FreeGroup X ⧸ N) = QuotientGroup.mk (φ g) :=
    (DFunLike.congr_fun hc g).symm
  exact QuotientGroup.eq.1 h3

theorem reach_perm {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G]
    (σ : Equiv.Perm ι) : ∀ p : ι → G, Reach p (fun i => p (σ i)) := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · intro p
    exact reach_of_eq rfl
  · intro f x y _ ih p
    have h1 : Reach p (p ∘ Equiv.swap x y) :=
      Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨x, y, rfl⟩)))
    exact Relation.ReflTransGen.trans h1 (ih (p ∘ Equiv.swap x y))

theorem exists_perm {n : ℕ} (I J : Finset (Fin n)) (h : I.card = J.card) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, i ∈ I ↔ π i ∈ J := by
  obtain ⟨π, h1⟩ : ∃ π : Equiv.Perm (Fin n), ∀ i, i ∈ I → π i ∈ J := by
    let e : {x // x ∈ I} ≃ {x // x ∈ J} := Finset.equivOfCardEq h
    exact ⟨e.extendSubtype, fun i hi => e.extendSubtype_mem i hi⟩
  have h2 : I.map π.toEmbedding = J := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
      exact h1 i hi
    · exact le_of_eq (by rw [Finset.card_map, h])
  refine ⟨π, fun i => ⟨h1 i, fun hi => ?_⟩⟩
  have hi' : π i ∈ I.map π.toEmbedding := by
    rw [h2]
    exact hi
  obtain ⟨k, hk, hk'⟩ := Finset.mem_map.1 hi'
  have hki : k = i := π.injective hk'
  rw [← hki]
  exact hk

/-- Below a minimal counterexample, any proper elimination leads to the trivial
presentation. -/
theorem descent {n : ℕ}
    (H : ∀ m, m < n → ∀ r : Fin m → FreeGroup (Fin m), PresentsTrivial r →
      Reach r (fun i => FreeGroup.of i))
    (s : Fin n → FreeGroup (Fin n))
    (hs : Subgroup.normalClosure (Set.range s) = ⊤)
    (I J : Finset (Fin n)) (hJ : J.Nonempty) (hJ' : J ≠ Finset.univ)
    (hE : Eliminates s I J) : Reach s (fun i => FreeGroup.of i) := by
  obtain ⟨hcard, w, hw, hK⟩ := hE
  obtain ⟨π, hπ⟩ := exists_perm I J hcard
  obtain ⟨i0, hi0⟩ : ∃ i, i ∈ I := by
    obtain ⟨j, hj⟩ := hJ
    refine ⟨π.symm j, (hπ _).2 ?_⟩
    rw [π.apply_symm_apply]
    exact hj
  obtain ⟨i1, hi1⟩ : ∃ i, i ∉ I := by
    by_contra hcon
    apply hJ'
    apply Finset.eq_univ_iff_forall.2
    intro k
    by_contra hk
    apply hcon
    refine ⟨π.symm k, fun h => hk ?_⟩
    have h' := (hπ _).1 h
    rw [π.apply_symm_apply] at h'
    exact h'
  -- first descent: kill the relators in `I`
  obtain ⟨σ1, hσ1⟩ : ∃ σ : FreeGroup {k // ¬ k ∈ J} →* FreeGroup (Fin n),
      ∀ k, σ (FreeGroup.of k) = FreeGroup.of k.1 :=
    ⟨FreeGroup.lift (fun k => FreeGroup.of k.1), fun k => by simp⟩
  have hle : Subgroup.closure
      {g : FreeGroup (Fin n) | ∃ k, k ∉ J ∧ g = FreeGroup.of k} ≤ σ1.range := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨k, hk, rfl⟩
    exact MonoidHom.mem_range.2 ⟨FreeGroup.of ⟨k, hk⟩, hσ1 ⟨k, hk⟩⟩
  have hv0 : ∀ j : Fin n, ∃ v : FreeGroup {k // ¬ k ∈ J}, j ∈ J → σ1 v = w j := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨v, hv⟩ := MonoidHom.mem_range.1 (hle (hw j hj))
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose v hv using hv0
  obtain ⟨ρ1, hρJ, hρC⟩ : ∃ ρ : FreeGroup (Fin n) →* FreeGroup {k // ¬ k ∈ J},
      (∀ j, j ∈ J → ρ (FreeGroup.of j) = v j) ∧
      (∀ k (h : ¬ k ∈ J), ρ (FreeGroup.of k) = FreeGroup.of ⟨k, h⟩) :=
    ⟨FreeGroup.lift (fun k => if h : k ∈ J then v k else FreeGroup.of ⟨k, h⟩),
      fun j hj => by simp [hj], fun k hk => by simp [hk]⟩
  have hρσ1 : ∀ y, ρ1 (σ1 y) = y := by
    intro y
    have h : ρ1.comp σ1 = MonoidHom.id _ := by
      ext k
      exact (congrArg ρ1 (hσ1 k)).trans (hρC k.1 k.2)
    exact DFunLike.congr_fun h y
  have hker : Subgroup.normalClosure
      {g : FreeGroup (Fin n) | ∃ j, j ∈ J ∧ g = (w j)⁻¹ * FreeGroup.of j} ≤ ρ1.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, hj, rfl⟩
    have h : ρ1 ((w j)⁻¹ * FreeGroup.of j) = 1 := by
      rw [map_mul, map_inv, ← hv j hj, hρσ1, hρJ j hj, inv_mul_cancel]
    exact MonoidHom.mem_ker.2 h
  have h1 : ∀ i, i ∈ I → ρ1 (s i) = 1 := by
    intro i hi
    have h : s i ∈ Subgroup.normalClosure (s '' (I : Set (Fin n))) :=
      Subgroup.subset_normalClosure ⟨i, Finset.mem_coe.2 hi, rfl⟩
    rw [hK] at h
    exact MonoidHom.mem_ker.1 (hker h)
  have h2 : ∀ g, g⁻¹ * σ1 (ρ1 g) ∈
      Subgroup.normalClosure (s '' (I : Set (Fin n))) := by
    refine congr_gen _ (σ1.comp ρ1) (fun k => ?_)
    show (FreeGroup.of k)⁻¹ * σ1 (ρ1 (FreeGroup.of k)) ∈
      Subgroup.normalClosure (s '' (I : Set (Fin n)))
    by_cases hk : k ∈ J
    · rw [hρJ k hk, hv k hk, hK]
      have h0 : (w k)⁻¹ * FreeGroup.of k ∈ Subgroup.normalClosure
          {g : FreeGroup (Fin n) | ∃ j, j ∈ J ∧ g = (w j)⁻¹ * FreeGroup.of j} :=
        Subgroup.subset_normalClosure ⟨k, hk, rfl⟩
      have h3 := inv_mem h0
      have e3 : ((w k)⁻¹ * FreeGroup.of k)⁻¹ = (FreeGroup.of k)⁻¹ * w k := by group
      rw [e3] at h3
      exact h3
    · have h3 : σ1 (FreeGroup.of ⟨k, hk⟩) = FreeGroup.of k := hσ1 ⟨k, hk⟩
      rw [hρC k hk, h3, inv_mul_cancel]
      exact one_mem _
  obtain ⟨eA, heA⟩ : ∃ eA : {i // ¬ i ∈ I} ≃ {k // ¬ k ∈ J}, ∀ i, (eA i).1 = π i.1 :=
    ⟨π.subtypeEquiv (fun i => not_congr (hπ i)), fun _ => rfl⟩
  obtain ⟨t, htI, htC⟩ : ∃ t : Fin n → FreeGroup (Fin n),
      (∀ i, i ∈ I → t i = s i) ∧ (∀ i, ¬ i ∈ I → t i = FreeGroup.of (π i)) :=
    ⟨fun i => if i ∈ I then s i else FreeGroup.of (π i),
      fun i hi => if_pos hi, fun i hi => if_neg hi⟩
  have hA : Reach s t :=
    step (fun i => i ∈ I) s ρ1 σ1 hρσ1 h1 h2 hs (fun i => eA i)
      (fun p hp => use_min H (fun i => ¬ i ∈ I) i0 (not_not.2 hi0) eA p hp) t htI
      (fun i h => (htC i h).trans
        ((congrArg FreeGroup.of (heA ⟨i, h⟩)).symm.trans (hσ1 (eA ⟨i, h⟩)).symm))
  -- second descent: kill the generators outside `J`
  obtain ⟨σ2, hσ2⟩ : ∃ σ : FreeGroup {k // ¬ ¬ k ∈ J} →* FreeGroup (Fin n),
      ∀ k, σ (FreeGroup.of k) = FreeGroup.of k.1 :=
    ⟨FreeGroup.lift (fun k => FreeGroup.of k.1), fun k => by simp⟩
  obtain ⟨ρ2, hρ2C, hρ2J⟩ : ∃ ρ : FreeGroup (Fin n) →* FreeGroup {k // ¬ ¬ k ∈ J},
      (∀ k, ¬ k ∈ J → ρ (FreeGroup.of k) = 1) ∧
      (∀ k (h : ¬ ¬ k ∈ J), ρ (FreeGroup.of k) = FreeGroup.of ⟨k, h⟩) := by
    refine ⟨FreeGroup.lift
      (fun k => if h : ¬ k ∈ J then 1 else FreeGroup.of ⟨k, h⟩), ?_, ?_⟩
    · intro k hk
      rw [FreeGroup.lift_apply_of]
      exact dif_pos hk
    · intro k hk
      rw [FreeGroup.lift_apply_of]
      exact dif_neg hk
  have hρσ2 : ∀ y, ρ2 (σ2 y) = y := by
    intro y
    have h : ρ2.comp σ2 = MonoidHom.id _ := by
      ext k
      exact (congrArg ρ2 (hσ2 k)).trans (hρ2J k.1 k.2)
    exact DFunLike.congr_fun h y
  have h1' : ∀ i, ¬ i ∈ I → ρ2 (t i) = 1 := by
    intro i hi
    rw [htC i hi]
    exact hρ2C (π i) (fun h => hi ((hπ i).2 h))
  have h2' : ∀ g, g⁻¹ * σ2 (ρ2 g) ∈ Subgroup.normalClosure
      {g : FreeGroup (Fin n) | ∃ i, ¬ i ∈ I ∧ t i = g} := by
    refine congr_gen _ (σ2.comp ρ2) (fun k => ?_)
    show (FreeGroup.of k)⁻¹ * σ2 (ρ2 (FreeGroup.of k)) ∈ Subgroup.normalClosure
      {g : FreeGroup (Fin n) | ∃ i, ¬ i ∈ I ∧ t i = g}
    by_cases hk : k ∈ J
    · have hk2 : ¬ ¬ k ∈ J := not_not.2 hk
      have h3 : σ2 (FreeGroup.of ⟨k, hk2⟩) = FreeGroup.of k := hσ2 ⟨k, hk2⟩
      rw [hρ2J k hk2, h3, inv_mul_cancel]
      exact one_mem _
    · rw [hρ2C k hk, map_one, mul_one]
      have hi : ¬ π.symm k ∈ I := by
        intro h
        have h' := (hπ _).1 h
        rw [π.apply_symm_apply] at h'
        exact hk h'
      have h0 : FreeGroup.of k ∈ Subgroup.normalClosure
          {g : FreeGroup (Fin n) | ∃ i, ¬ i ∈ I ∧ t i = g} := by
        refine Subgroup.subset_normalClosure ⟨π.symm k, hi, ?_⟩
        rw [htC _ hi, π.apply_symm_apply]
      exact inv_mem h0
  obtain ⟨eB, heB⟩ : ∃ eB : {i // ¬ ¬ i ∈ I} ≃ {k // ¬ ¬ k ∈ J},
      ∀ i, (eB i).1 = π i.1 :=
    ⟨π.subtypeEquiv (fun i => not_congr (not_congr (hπ i))), fun _ => rfl⟩
  have hB : Reach t (fun i => FreeGroup.of (π i)) :=
    step (fun i => ¬ i ∈ I) t ρ2 σ2 hρσ2 h1' h2' (top_reach hA hs) (fun i => eB i)
      (fun p hp => use_min H (fun i => ¬ ¬ i ∈ I) i1 (not_not.2 hi1) eB p hp)
      (fun i => FreeGroup.of (π i)) (fun i hi => (htC i hi).symm)
      (fun i h => (congrArg FreeGroup.of (heB ⟨i, h⟩)).symm.trans (hσ2 (eB ⟨i, h⟩)).symm)
  have hC : Reach (fun i => (FreeGroup.of (π i) : FreeGroup (Fin n)))
      (fun i => FreeGroup.of i) := by
    have h := reach_perm π.symm (fun i => (FreeGroup.of (π i) : FreeGroup (Fin n)))
    have e : (fun i => (FreeGroup.of (π (π.symm i)) : FreeGroup (Fin n))) =
        fun i => FreeGroup.of i := by
      funext i
      rw [π.apply_symm_apply]
    exact Relation.ReflTransGen.trans h (reach_of_eq e)
  exact Relation.ReflTransGen.trans hA (Relation.ReflTransGen.trans hB hC)

/-- In rank at most one, every balanced presentation of the trivial group reduces. -/
theorem small {n : ℕ} (hn : n < 2) (r : Fin n → FreeGroup (Fin n))
    (hr : PresentsTrivial r) : Reach r (fun i => FreeGroup.of i) := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · exact reach_of_eq (funext fun i => i.elim0)
  · have hr' : Subgroup.normalClosure (Set.range r) = ⊤ := hr
    have hz : ∀ g : FreeGroup (Fin 1), ∃ k : ℤ, g = (FreeGroup.of (0 : Fin 1)) ^ k := by
      intro g
      have hmem : ∀ i : Fin 1, (FreeGroup.of i : FreeGroup (Fin 1)) ∈
          Subgroup.zpowers (FreeGroup.of (0 : Fin 1)) := by
        intro i
        rw [Subsingleton.elim i 0]
        exact Subgroup.mem_zpowers _
      obtain ⟨f, hf⟩ : ∃ f : FreeGroup (Fin 1) →*
          Subgroup.zpowers (FreeGroup.of (0 : Fin 1)),
          ∀ i, f (FreeGroup.of i) = ⟨FreeGroup.of i, hmem i⟩ :=
        ⟨FreeGroup.lift (fun i => ⟨FreeGroup.of i, hmem i⟩), fun i => by simp⟩
      have hc : (Subgroup.zpowers (FreeGroup.of (0 : Fin 1))).subtype.comp f =
          MonoidHom.id _ := by
        ext i
        exact congrArg Subtype.val (hf i)
      have hg : ((f g : Subgroup.zpowers (FreeGroup.of (0 : Fin 1))) :
          FreeGroup (Fin 1)) = g := DFunLike.congr_fun hc g
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (f g).2
      exact ⟨k, (hk.trans hg).symm⟩
    obtain ⟨k, hk⟩ := hz (r 0)
    obtain ⟨φ, hφ⟩ : ∃ φ : FreeGroup (Fin 1) →* Multiplicative ℤ,
        φ (FreeGroup.of 0) = Multiplicative.ofAdd (1 : ℤ) :=
      ⟨FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)), by simp⟩
    have hle : Subgroup.normalClosure (Set.range r) ≤
        (Subgroup.zpowers (φ (r 0))).comap φ := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      show φ (r i) ∈ Subgroup.zpowers (φ (r 0))
      rw [Subsingleton.elim i 0]
      exact Subgroup.mem_zpowers _
    rw [hr'] at hle
    have hx : φ (FreeGroup.of 0) ∈ Subgroup.zpowers (φ (r 0)) :=
      hle (Subgroup.mem_top (FreeGroup.of 0))
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [hk, map_zpow, hφ, ← zpow_mul] at hm
    have key : ∀ z : ℤ,
        Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ z) = z := by
      intro z
      simp
    have h3 := congrArg Multiplicative.toAdd hm
    rw [key] at h3
    have h4 : k * m = 1 := h3
    have h5 : m * k = 1 := by
      rw [mul_comm]
      exact h4
    have hu : IsUnit k := ⟨⟨k, m, h4, h5⟩, rfl⟩
    rcases Int.isUnit_iff.1 hu with hk1 | hk1
    · refine reach_of_eq (funext fun i => ?_)
      show r i = FreeGroup.of i
      rw [Subsingleton.elim i 0, hk, hk1, zpow_one]
    · refine Relation.ReflTransGen.single (Or.inl ⟨0, funext fun i => ?_⟩)
      show FreeGroup.of i = Function.update r 0 (r 0)⁻¹ i
      rw [Subsingleton.elim i 0, Function.update_self, hk, hk1, zpow_neg_one, inv_inv]

theorem main : Hypothesis → Result := by
  intro h
  classical
  have h' : ∃ n : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
      PresentsTrivial r ∧ ¬ Reach r (fun i => FreeGroup.of i) := h
  obtain ⟨n, ⟨r, hr, hnr⟩, H⟩ : ∃ n : ℕ,
      (∃ r : Fin n → FreeGroup (Fin n),
        PresentsTrivial r ∧ ¬ Reach r (fun i => FreeGroup.of i)) ∧
      ∀ m, m < n → ∀ r : Fin m → FreeGroup (Fin m), PresentsTrivial r →
        Reach r (fun i => FreeGroup.of i) := by
    refine ⟨Nat.find h', Nat.find_spec h', ?_⟩
    intro m hm r hr
    by_contra hc
    exact Nat.find_min h' hm ⟨r, hr, hc⟩
  refine ⟨n, ?_, r, hr, ?_⟩
  · by_contra hn
    exact hnr (small (by omega) r hr)
  · intro s hs I J hJ hJ' hE
    have hs' : Reach r s := hs
    have h5 : Reach r (fun i => FreeGroup.of i) :=
      Relation.ReflTransGen.trans hs'
        (descent H s (top_reach hs' hr) I J hJ hJ' hE)
    exact hnr h5

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, hn, r, hr, h⟩
  refine ⟨n, r, hr, fun hreach => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  refine h _ hreach {z} {z} (Finset.singleton_nonempty z) ?_
    ⟨rfl, fun _ => 1, fun _ _ => one_mem _, ?_⟩
  · intro hu
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ ({z} : Finset (Fin n)) := by
      rw [hu]
      exact Finset.mem_univ _
    have h2 : (1 : ℕ) = z.val := congrArg Fin.val (Finset.mem_singleton.1 h1)
    omega
  · congr 1
    ext g
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by simpa using hj, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by simpa using hj, by simp⟩
