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
/-- One Andrews-Curtis move on a tuple of group elements indexed by any type `ι`:
invert an entry, multiply an entry by a different one, conjugate an entry, or swap two. -/
def Move {ι G : Type} [DecidableEq ι] [Group G] (p q : ι → G) : Prop :=
  (∃ i, q = Function.update p i (p i)⁻¹) ∨
  (∃ i j, i ≠ j ∧ q = Function.update p i (p i * p j)) ∨
  (∃ i, ∃ g : G, q = Function.update p i (g * p i * g⁻¹)) ∨
  (∃ i j, q = p ∘ Equiv.swap i j)

/-- `q` is obtained from `p` by finitely many moves. -/
abbrev Reach {ι G : Type} [DecidableEq ι] [Group G] (p q : ι → G) : Prop :=
  Relation.ReflTransGen Move p q

/-- The standard relators `x₁, …, xₙ`. -/
def std (n : ℕ) : Fin n → FreeGroup (Fin n) := fun i => FreeGroup.of i

/-- The relators `r` followed by `k` empty relators. -/
def pad {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (k : ℕ) :
    Fin n ⊕ Fin k → FreeGroup (Fin n) :=
  Sum.elim r (fun _ => 1)

/-- Cancellation of empty relators fails for presentations of the trivial group: some
`(r, 1^k)` is not equivalent to `(x, 1^k)`, but one more empty relator on both sides
makes them equivalent. -/
def Result : Prop :=
  ∃ n k : ℕ, ∃ r : Fin n → FreeGroup (Fin n),
    k < n ∧ PresentsTrivial r ∧
      ¬ Reach (pad r k) (pad (std n) k) ∧
      Reach (pad r (k + 1)) (pad (std n) (k + 1))

-- @@ Proof
section General

variable {ι G : Type} [DecidableEq ι] [Group G]

theorem Reach.trans {p q r : ι → G} (h1 : Reach p q) (h2 : Reach q r) : Reach p r :=
  Relation.ReflTransGen.trans h1 h2

theorem reach_of_eq {p q : ι → G} (h : p = q) : Reach p q := by
  subst h
  exact Relation.ReflTransGen.refl

theorem up_eq (p : ι → G) (i : ι) {a b : G} (h : a = b) :
    Reach (Function.update p i a) (Function.update p i b) := by
  subst h
  exact Relation.ReflTransGen.refl

theorem up_inv (p : ι → G) (i : ι) (a : G) :
    Reach (Function.update p i a) (Function.update p i a⁻¹) :=
  Relation.ReflTransGen.single (Or.inl ⟨i, by simp⟩)

theorem up_conj (p : ι → G) (i : ι) (a g : G) :
    Reach (Function.update p i a) (Function.update p i (g * a * g⁻¹)) :=
  Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨i, g, by simp⟩)))

theorem up_mul (p : ι → G) (i : ι) {j : ι} (hij : i ≠ j) (a : G) :
    Reach (Function.update p i a) (Function.update p i (a * p j)) :=
  Relation.ReflTransGen.single
    (Or.inr (Or.inl ⟨i, j, hij, by simp [Function.update_of_ne hij.symm]⟩))

/-- `g` can be multiplied onto the `i`-th entry, whatever that entry is. -/
def Absorb (p : ι → G) (i : ι) (g : G) : Prop :=
  ∀ a : G, Reach (Function.update p i a) (Function.update p i (a * g))

theorem absorb_one (p : ι → G) (i : ι) : Absorb p i 1 :=
  fun a => up_eq p i (mul_one a).symm

theorem absorb_mul (p : ι → G) (i : ι) {g h : G}
    (hg : Absorb p i g) (hh : Absorb p i h) : Absorb p i (g * h) :=
  fun a => Reach.trans (hg a) (Reach.trans (hh (a * g)) (up_eq p i (mul_assoc a g h)))

theorem absorb_inv (p : ι → G) (i : ι) {g : G}
    (hg : Absorb p i g) : Absorb p i g⁻¹ := by
  intro a
  have e : (g * (a⁻¹ * g) * g⁻¹)⁻¹ = a * g⁻¹ := by group
  exact Reach.trans (up_inv p i a)
    (Reach.trans (hg a⁻¹)
      (Reach.trans (up_conj p i (a⁻¹ * g) g)
        (Reach.trans (up_inv p i (g * (a⁻¹ * g) * g⁻¹)) (up_eq p i e))))

theorem absorb_conj (p : ι → G) (i : ι) {g : G} (c : G)
    (hg : Absorb p i g) : Absorb p i (c * g * c⁻¹) := by
  intro a
  have e : c * (c⁻¹ * a * c⁻¹⁻¹ * g) * c⁻¹ = a * (c * g * c⁻¹) := by group
  exact Reach.trans (up_conj p i a c⁻¹)
    (Reach.trans (hg (c⁻¹ * a * c⁻¹⁻¹))
      (Reach.trans (up_conj p i (c⁻¹ * a * c⁻¹⁻¹ * g) c) (up_eq p i e)))

theorem absorb_base (p : ι → G) (i : ι) {j : ι} (hij : i ≠ j) : Absorb p i (p j) :=
  fun a => up_mul p i hij a

/-- The absorbable elements form a subgroup. -/
def absorber (p : ι → G) (i : ι) : Subgroup G where
  carrier := {g | Absorb p i g}
  mul_mem' := fun {a b} ha hb => absorb_mul p i (g := a) (h := b) ha hb
  one_mem' := absorb_one p i
  inv_mem' := fun {a} ha => absorb_inv p i (g := a) ha

theorem absorber_normal (p : ι → G) (i : ι) : (absorber p i).Normal :=
  ⟨fun g hg c => absorb_conj p i (g := g) c hg⟩

theorem absorb_closure (p : ι → G) (i : ι) {T : Set G}
    (hT : ∀ t ∈ T, Absorb p i t) {g : G}
    (hg : g ∈ Subgroup.normalClosure T) : Absorb p i g := by
  have := absorber_normal p i
  have hle : Subgroup.normalClosure T ≤ absorber p i :=
    Subgroup.normalClosure_le_normal (fun t ht => hT t ht)
  exact hle hg

theorem replace_one (p : ι → G) (i : ι) {T : Set G}
    (hT : ∀ t ∈ T, Absorb p i t) {b : G}
    (hb : (p i)⁻¹ * b ∈ Subgroup.normalClosure T) :
    Reach p (Function.update p i b) := by
  have h := absorb_closure p i hT hb (p i)
  rw [Function.update_eq_self, mul_inv_cancel_left] at h
  exact h

/-- If the entries outside `s` normally generate the group, then the entries inside `s`
can be replaced by anything. -/
theorem replace_many {T : Set G} (hTop : Subgroup.normalClosure T = ⊤)
    (q : ι → G) (s : Finset ι) :
    ∀ p : ι → G, (∀ j, j ∉ s → p j = q j) →
      (∀ t ∈ T, ∃ j, j ∉ s ∧ q j = t) → Reach p q := by
  refine Finset.induction_on s ?_ ?_
  · intro p hp _
    exact reach_of_eq (funext fun j => hp j (by simp))
  · intro i s' hi ih p hp hT
    have h1 : Reach p (Function.update p i (q i)) := by
      refine replace_one p i (T := T) ?_ ?_
      · intro t ht
        obtain ⟨j, hj, hjt⟩ := hT t ht
        have hij : i ≠ j := by
          intro h
          apply hj
          rw [← h]
          exact Finset.mem_insert_self _ _
        have hpj : p j = t := (hp j hj).trans hjt
        rw [← hpj]
        exact absorb_base p i hij
      · rw [hTop]
        exact Subgroup.mem_top _
    have h2 : Reach (Function.update p i (q i)) q := by
      apply ih
      · intro j hj
        by_cases hji : j = i
        · subst hji
          simp
        · rw [Function.update_of_ne hji]
          exact hp j (by simp [hji, hj])
      · intro t ht
        obtain ⟨j, hj, hjt⟩ := hT t ht
        exact ⟨j, fun h => hj (Finset.mem_insert_of_mem h), hjt⟩
    exact Reach.trans h1 h2

end General

theorem std_trivial (n : ℕ) : PresentsTrivial (std n) := by
  unfold PresentsTrivial
  have hgen : ∀ i : Fin n,
      ((std n i : FreeGroup (Fin n)) :
        FreeGroup (Fin n) ⧸ Subgroup.normalClosure (Set.range (std n))) = 1 :=
    fun i => (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  have key : QuotientGroup.mk' (Subgroup.normalClosure (Set.range (std n))) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    exact hgen i
  refine (Subgroup.eq_top_iff' _).2 (fun x => ?_)
  have hx : ((x : FreeGroup (Fin n)) :
      FreeGroup (Fin n) ⧸ Subgroup.normalClosure (Set.range (std n))) = 1 :=
    DFunLike.congr_fun key x
  exact (QuotientGroup.eq_one_iff x).1 hx

/-- With `n` empty relators added, every balanced presentation of the trivial group on
`n` generators reduces to the standard one. -/
theorem collapse {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (hr : PresentsTrivial r) :
    Reach (pad r n) (pad (std n) n) := by
  have h1 : Reach (pad r n) (Sum.elim r (std n) : Fin n ⊕ Fin n → FreeGroup (Fin n)) := by
    refine replace_many (T := Set.range r) hr _
      (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)) _ ?_ ?_
    · rintro (a | b) hj
      · rfl
      · exact (hj (by simp)).elim
    · rintro t ⟨a, rfl⟩
      exact ⟨Sum.inl a, by simp, rfl⟩
  have h2 : Reach (Sum.elim r (std n) : Fin n ⊕ Fin n → FreeGroup (Fin n))
      (Sum.elim (std n) (std n) : Fin n ⊕ Fin n → FreeGroup (Fin n)) := by
    refine replace_many (T := Set.range (std n)) (std_trivial n) _
      (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)) _ ?_ ?_
    · rintro (a | b) hj
      · exact (hj (by simp)).elim
      · rfl
    · rintro t ⟨a, rfl⟩
      exact ⟨Sum.inr a, by simp, rfl⟩
  have h3 : Reach (Sum.elim (std n) (std n) : Fin n ⊕ Fin n → FreeGroup (Fin n))
      (pad (std n) n) := by
    refine replace_many (T := Set.range (std n)) (std_trivial n) _
      (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)) _ ?_ ?_
    · rintro (a | b) hj
      · rfl
      · exact (hj (by simp)).elim
    · rintro t ⟨a, rfl⟩
      exact ⟨Sum.inl a, by simp, rfl⟩
  exact Reach.trans h1 (Reach.trans h2 h3)

theorem swap_inl {n k : ℕ} (i j a : Fin n) :
    Equiv.swap (Sum.inl i : Fin n ⊕ Fin k) (Sum.inl j) (Sum.inl a)
      = Sum.inl (Equiv.swap i j a) := by
  simp only [Equiv.swap_apply_def]
  by_cases h1 : a = i
  · subst h1
    simp
  · by_cases h2 : a = j
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem upd_inl {n k : ℕ} (p : Fin n ⊕ Fin k → FreeGroup (Fin n)) (i : Fin n)
    (v : FreeGroup (Fin n)) :
    Function.update p (Sum.inl i) v ∘ Sum.inl
      = Function.update (p ∘ Sum.inl) i v := by
  funext a
  by_cases h : a = i
  · subst h
    simp
  · simp [h]

/-- With no empty relators, a move is an ordinary Andrews-Curtis move. -/
theorem unpad_step {n : ℕ} {p q : Fin n ⊕ Fin 0 → FreeGroup (Fin n)} (h : Move p q) :
    ACStep (p ∘ Sum.inl) (q ∘ Sum.inl) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · rcases i with i | i
    · exact Or.inl ⟨i, upd_inl p i _⟩
    · exact i.elim0
  · rcases i with i | i
    · rcases j with j | j
      · exact Or.inr (Or.inl
          ⟨i, j, fun h => hij (congrArg Sum.inl h), upd_inl p i _⟩)
      · exact j.elim0
    · exact i.elim0
  · rcases i with i | i
    · exact Or.inr (Or.inr (Or.inl ⟨i, g, upd_inl p i _⟩))
    · exact i.elim0
  · rcases i with i | i
    · rcases j with j | j
      · exact Or.inr (Or.inr (Or.inr
          ⟨i, j, funext fun a => congrArg p (swap_inl i j a)⟩))
      · exact j.elim0
    · exact i.elim0

theorem unpad {n : ℕ} {p q : Fin n ⊕ Fin 0 → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen Move p q) :
    Relation.ReflTransGen ACStep (p ∘ Sum.inl) (q ∘ Sum.inl) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (unpad_step hbc)

theorem exists_jump (P : ℕ → Prop) (h0 : ¬ P 0) :
    ∀ n, P n → ∃ k, k < n ∧ ¬ P k ∧ P (k + 1) := by
  intro n
  induction n with
  | zero => intro h; exact (h0 h).elim
  | succ n ih =>
    intro hn
    by_cases h : P n
    · obtain ⟨k, hk, h1, h2⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, h, hn⟩

theorem main : Hypothesis → Result := by
  rintro ⟨n, r, hr, hnot⟩
  have h0 : ¬ Reach (pad r 0) (pad (std n) 0) := by
    intro h
    have h' := unpad h
    exact hnot h'
  obtain ⟨k, hk, h1, h2⟩ :=
    exists_jump (fun j => Reach (pad r j) (pad (std n) j)) h0 n (collapse r hr)
  exact ⟨n, k, r, hk, hr, h1, h2⟩

theorem pad_upd {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i : Fin n)
    (v : FreeGroup (Fin n)) (k : ℕ) :
    pad (Function.update r i v) k = Function.update (pad r k) (Sum.inl i) v := by
  funext x
  rcases x with a | b
  · by_cases h : a = i
    · subst h
      simp [pad]
    · simp [pad, h]
  · simp [pad]

theorem pad_swap {n : ℕ} (r : Fin n → FreeGroup (Fin n)) (i j : Fin n) (k : ℕ) :
    pad (r ∘ Equiv.swap i j) k
      = pad r k ∘ Equiv.swap (Sum.inl i : Fin n ⊕ Fin k) (Sum.inl j) := by
  funext x
  rcases x with a | b
  · exact (congrArg (pad r k) (swap_inl i j a)).symm
  · have h : Equiv.swap (Sum.inl i : Fin n ⊕ Fin k) (Sum.inl j) (Sum.inr b) = Sum.inr b :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    exact (congrArg (pad r k) h).symm

theorem pad_step {n : ℕ} (k : ℕ) {r s : Fin n → FreeGroup (Fin n)} (h : ACStep r s) :
    Move (pad r k) (pad s k) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, rfl⟩
  · exact Or.inl ⟨Sum.inl i, pad_upd r i _ k⟩
  · exact Or.inr (Or.inl
      ⟨Sum.inl i, Sum.inl j, fun h => hij (Sum.inl.inj h), pad_upd r i _ k⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Sum.inl i, g, pad_upd r i _ k⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Sum.inl i, Sum.inl j, pad_swap r i j k⟩))

theorem pad_reach {n : ℕ} (k : ℕ) {r s : Fin n → FreeGroup (Fin n)}
    (h : Relation.ReflTransGen ACStep r s) : Reach (pad r k) (pad s k) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (pad_step k hbc)

theorem reverse : Result → Hypothesis := by
  rintro ⟨n, k, r, _, hr, hnot, _⟩
  refine ⟨n, r, hr, fun h => hnot ?_⟩
  have h' : Relation.ReflTransGen ACStep r (std n) := h
  exact pad_reach k h'
