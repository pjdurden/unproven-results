-- @@ Hyp
/-- Relation symbols: a single one, of arity two. -/
inductive BinRel : ℕ → Type
  | rel : BinRel 2

/-- The first-order language with one binary relation symbol and no function symbols. -/
def binLang : FirstOrder.Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := BinRel

/-- A set-sized structure carrying one binary relation. -/
structure BinStr : Type 1 where
  carrier : Type
  str : binLang.Structure carrier

instance (A : BinStr) : binLang.Structure A.carrier := A.str

/-- Vopenka's principle: every class of binary-relation structures that is not
set-sized has two distinct members, one of which elementarily embeds in the other. -/
def Hypothesis : Prop :=
  ∀ S : Set BinStr, ¬ Small.{0} (↥S) →
    ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier)

-- @@ Stmt
/-- In every ordinal-indexed family of groups, some member embeds as a subgroup
(via an injective homomorphism) into a member with a different index. -/
def Result : Prop :=
  ∀ (G : Ordinal.{0} → Type) [∀ α, Group (G α)],
    ∃ α β : Ordinal.{0}, α ≠ β ∧ ∃ f : G α →* G β, Function.Injective f

-- @@ Proof
def relAux {X : Type} (R : X → X → Prop) : (n : ℕ) → BinRel n → (Fin n → X) → Prop
  | _, BinRel.rel, xs => R (xs 0) (xs 1)

def relStr {X : Type} (R : X → X → Prop) : binLang.Structure X where
  funMap := fun f _ => Empty.elim f
  RelMap := fun {n} r xs => relAux R n r xs

def encRel (G : Type) [Mul G] : G ⊕ (G × G) → G ⊕ (G × G) → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl a, Sum.inr p => p.1 = a
  | Sum.inr p, Sum.inl b => p.2 = b
  | Sum.inr p, Sum.inr q => p = q ∨ q = (p.1 * p.2, p.1 * p.2)

def encGrp (G : Type) [Group G] : BinStr := ⟨G ⊕ (G × G), relStr (encRel G)⟩

def encFam (G : Ordinal.{0} → Type) [∀ α, Group (G α)] (α : Ordinal.{0}) : BinStr :=
  encGrp (G α)

theorem decodeFun {G H : Type} [Group G] [Group H] (e : G ⊕ (G × G) → H ⊕ (H × H))
    (he : Function.Injective e) (hr : ∀ x y, encRel H (e x) (e y) ↔ encRel G x y) :
    ∃ f : G →* H, Function.Injective f := by
  have h1 : ∀ a : G, ∃ b : H, e (Sum.inl a) = Sum.inl b := by
    intro a
    rcases hq : e (Sum.inl a) with b | q
    · exact ⟨b, rfl⟩
    · exfalso
      have h := (hr (Sum.inl a) (Sum.inl a)).1
      rw [hq] at h
      exact h (Or.inl rfl)
  choose f hf using h1
  have h2 : ∀ a b : G, e (Sum.inr (a, b)) = Sum.inr (f a, f b) := by
    intro a b
    rcases hq : e (Sum.inr (a, b)) with c | q
    · exfalso
      have h := (hr (Sum.inr (a, b)) (Sum.inr (a, b))).2 (Or.inl rfl)
      rw [hq] at h
      exact h
    · have h3 := (hr (Sum.inl a) (Sum.inr (a, b))).2 rfl
      have h4 := (hr (Sum.inr (a, b)) (Sum.inl b)).2 rfl
      rw [hf, hq] at h3
      rw [hf, hq] at h4
      have h3' : q.1 = f a := h3
      have h4' : q.2 = f b := h4
      exact congrArg Sum.inr (Prod.ext h3' h4')
  have h5 : ∀ a b : G, ((f a, f b) = (f (a * b), f (a * b))) ∨
      ((f (a * b), f (a * b)) = (f a * f b, f a * f b)) := by
    intro a b
    have h := (hr (Sum.inr (a, b)) (Sum.inr (a * b, a * b))).2 (Or.inr rfl)
    rw [h2, h2] at h
    exact h
  have finj : Function.Injective f := by
    intro a b hab
    have h : e (Sum.inl a) = e (Sum.inl b) := by rw [hf, hf, hab]
    exact Sum.inl_injective (he h)
  by_cases hG : ∃ c : G, c ≠ 1
  · obtain ⟨c, hc⟩ := hG
    have f1 : f 1 = 1 := by
      rcases h5 1 c with h | h
      · exfalso
        have e1 : f 1 = f (1 * c) := congrArg Prod.fst h
        rw [one_mul] at e1
        exact hc (finj e1).symm
      · have e1 : f (1 * c) = f 1 * f c := congrArg Prod.fst h
        rw [one_mul] at e1
        exact mul_right_cancel (b := f c) (by rw [one_mul]; exact e1.symm)
    have hmul : ∀ a b : G, f (a * b) = f a * f b := by
      intro a b
      rcases h5 a b with h | h
      · have e1 : f a = f (a * b) := congrArg Prod.fst h
        have e2 : f b = f (a * b) := congrArg Prod.snd h
        have ha : a = a * b := finj e1
        have hb : b = a * b := finj e2
        have hb1 : b = 1 := by
          have h' : a * 1 = a * b := by rw [mul_one]; exact ha
          exact (mul_left_cancel h').symm
        have ha1 : a = 1 := by
          have h' : 1 * b = a * b := by rw [one_mul]; exact hb
          exact (mul_right_cancel h').symm
        subst ha1
        subst hb1
        rw [one_mul, f1, one_mul]
      · exact congrArg Prod.fst h
    exact ⟨⟨⟨f, f1⟩, hmul⟩, finj⟩
  · push_neg at hG
    exact ⟨1, fun x y _ => (hG x).trans (hG y).symm⟩

theorem decode {G H : Type} [Group G] [Group H]
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (encGrp G).carrier (encGrp H).carrier) :
    ∃ f : G →* H, Function.Injective f := by
  have hr : ∀ x y : G ⊕ (G × G), encRel H (φ x) (φ y) ↔ encRel G x y := by
    intro x y
    have h := φ.map_rel (n := 2) BinRel.rel ![x, y]
    exact h
  exact decodeFun (⇑φ) φ.injective hr

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro G inst
  have key : ∀ α β : Ordinal.{0},
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang
        (encFam G α).carrier (encFam G β).carrier) →
      ∃ f : G α →* G β, Function.Injective f := by
    intro α β hne
    obtain ⟨φ⟩ := hne
    exact decode (G := G α) (H := G β) φ
  by_cases hinj : Function.Injective (encFam G)
  · have hns : ¬ Small.{0} (↥(Set.range (encFam G))) := by
      intro hs
      have hf : Function.Injective
          (fun α : Ordinal.{0} => (⟨encFam G α, α, rfl⟩ : Set.range (encFam G))) :=
        fun a b h => hinj (congrArg Subtype.val h)
      exact not_small_ordinal.{0, 0} (@small_of_injective _ _ hs _ hf)
    obtain ⟨A, ⟨α, rfl⟩, B, ⟨β, rfl⟩, hne, hemb⟩ := hyp (Set.range (encFam G)) hns
    exact ⟨α, β, fun h => hne (congrArg (encFam G) h), key α β hemb⟩
  · obtain ⟨α, β, hEq, hne⟩ : ∃ α β : Ordinal.{0}, encFam G α = encFam G β ∧ α ≠ β := by
      by_contra hc
      apply hinj
      intro a b hab
      by_contra hab'
      exact hc ⟨a, b, hab, hab'⟩
    refine ⟨α, β, hne, key α β ?_⟩
    rw [hEq]
    exact ⟨⟨id, by intros; exact Iff.rfl⟩⟩
