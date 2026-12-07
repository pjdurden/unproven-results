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
def Result : Prop :=
  ∀ r : ∀ o : Ordinal.{0}, o.ToType → o.ToType → Prop,
    ∃ o o' : Ordinal.{0}, o < o' ∧
      ∃ f : o.ToType → o'.ToType, StrictMono f ∧
        ∀ a b : o.ToType, a ≠ b → (r o a b ↔ r o' (f a) (f b))

-- @@ Proof
/-- The coding relation on two copies of `o`. -/
def codeRel (o : Ordinal.{0}) (r : o.ToType → o.ToType → Prop) :
    o.ToType ⊕ o.ToType → o.ToType ⊕ o.ToType → Prop
  | Sum.inl a, Sum.inl b => a ≤ b
  | Sum.inr a, Sum.inr b => a ≠ b ∧ r a b
  | Sum.inl a, Sum.inr b => a = b
  | Sum.inr _, Sum.inl _ => False

def codeStr (o : Ordinal.{0}) (r : o.ToType → o.ToType → Prop) :
    binLang.Structure (o.ToType ⊕ o.ToType) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun R x =>
    BinRel.casesOn (motive := fun n _ => (Fin n → o.ToType ⊕ o.ToType) → Prop) R
      (fun v => codeRel o r (v 0) (v 1)) x

def code (o : Ordinal.{0}) (r : o.ToType → o.ToType → Prop) : BinStr :=
  ⟨o.ToType ⊕ o.ToType, codeStr o r⟩

theorem relMap_code (o : Ordinal.{0}) (r : o.ToType → o.ToType → Prop)
    (v : Fin 2 → (code o r).carrier) :
    FirstOrder.Language.Structure.RelMap (L := binLang) (BinRel.rel : binLang.Relations 2) v ↔
      codeRel o r (v 0) (v 1) := Iff.rfl

theorem emb_iff {o o' : Ordinal.{0}} {r : o.ToType → o.ToType → Prop}
    {r' : o'.ToType → o'.ToType → Prop}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (code o r).carrier (code o' r').carrier)
    (x y : o.ToType ⊕ o.ToType) :
    codeRel o' r' (φ x) (φ y) ↔ codeRel o r x y := by
  have h := φ.map_rel (BinRel.rel : binLang.Relations 2) ![x, y]
  exact h

theorem emb_data {o o' : Ordinal.{0}} {r : o.ToType → o.ToType → Prop}
    {r' : o'.ToType → o'.ToType → Prop}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (code o r).carrier (code o' r').carrier) :
    ∃ f : o.ToType → o'.ToType, (∀ a b, f a ≤ f b ↔ a ≤ b) ∧
      ∀ a b, (f a ≠ f b ∧ r' (f a) (f b)) ↔ (a ≠ b ∧ r a b) := by
  have key := emb_iff φ
  have hl : ∀ a : o.ToType, ∃ c : o'.ToType,
      φ (Sum.inl a) = (Sum.inl c : o'.ToType ⊕ o'.ToType) := by
    intro a
    rcases hφ : φ (Sum.inl a) with c | c
    · exact ⟨c, rfl⟩
    · have h := key (Sum.inl a) (Sum.inl a)
      simp [hφ, codeRel] at h
  choose f hf using hl
  have hr : ∀ a : o.ToType, φ (Sum.inr a) = (Sum.inr (f a) : o'.ToType ⊕ o'.ToType) := by
    intro a
    rcases hφ : φ (Sum.inr a) with c | c
    · have h1 := key (Sum.inr a) (Sum.inr a)
      simp [hφ, codeRel] at h1
    · have h2 := key (Sum.inl a) (Sum.inr a)
      simp [hf, hφ, codeRel] at h2
      subst h2
      rfl
  refine ⟨f, fun a b => ?_, fun a b => ?_⟩
  · have h := key (Sum.inl a) (Sum.inl b)
    simpa [hf, codeRel] using h
  · have h := key (Sum.inr a) (Sum.inr b)
    simpa [hr, codeRel] using h

theorem ord_le {o o' : Ordinal.{0}} (f : o.ToType → o'.ToType)
    (hf : ∀ a b, f a ≤ f b ↔ a ≤ b) : o ≤ o' := by
  have e : o.ToType ↪o o'.ToType := OrderEmbedding.ofMapLEIff f hf
  have h1 : @Ordinal.type o.ToType (· < ·) _ ≤ @Ordinal.type o'.ToType (· < ·) _ :=
    Ordinal.type_le_iff'.2 ⟨e.ltEmbedding⟩
  rwa [Ordinal.type_toType, Ordinal.type_toType] at h1

theorem code_le {o o' : Ordinal.{0}} {r : o.ToType → o.ToType → Prop}
    {r' : o'.ToType → o'.ToType → Prop}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang (code o r).carrier (code o' r').carrier) :
    o ≤ o' := by
  obtain ⟨f, hfle, -⟩ := emb_data φ
  exact ord_le f hfle

theorem code_inj (r : ∀ o : Ordinal.{0}, o.ToType → o.ToType → Prop) :
    Function.Injective (fun o : Ordinal.{0} => code o (r o)) := by
  have key : ∀ A B : BinStr, A = B →
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) := by
    rintro A B rfl
    exact ⟨{ toFun := id, map_formula' := by intros; exact Iff.rfl }⟩
  intro o o' h
  have h' : code o (r o) = code o' (r o') := h
  obtain ⟨φ⟩ := key _ _ h'
  obtain ⟨ψ⟩ := key _ _ h'.symm
  exact le_antisymm (code_le φ) (code_le ψ)

theorem not_small_range (r : ∀ o : Ordinal.{0}, o.ToType → o.ToType → Prop) :
    ¬ Small.{0} (Set.range (fun o : Ordinal.{0} => code o (r o))) := by
  intro hs
  have hinj : Function.Injective
      (fun o : Ordinal.{0} =>
        (⟨code o (r o), Set.mem_range_self o⟩ :
          Set.range (fun o : Ordinal.{0} => code o (r o)))) := by
    intro a b hab
    exact code_inj r (congrArg Subtype.val hab)
  have : Small.{0} Ordinal.{0} := small_of_injective hinj
  exact not_small_ordinal.{0, 0} this

theorem main : Hypothesis → Result := by
  intro hV r
  have hS := not_small_range r
  obtain ⟨A, ⟨o, rfl⟩, B, ⟨o', rfl⟩, hne, ⟨φ⟩⟩ := hV _ hS
  obtain ⟨f, hfle, hfg⟩ := emb_data φ
  have hoo : o ≤ o' := ord_le f hfle
  have hne' : o ≠ o' := by
    rintro rfl
    exact hne rfl
  have hmono : StrictMono f := by
    intro a b hab
    refine lt_of_le_of_ne ((hfle a b).2 hab.le) (fun h => ?_)
    exact (not_lt.2 ((hfle b a).1 (le_of_eq h.symm))) hab
  refine ⟨o, o', lt_of_le_of_ne hoo hne', f, hmono, fun a b hab => ?_⟩
  have hf' : f a ≠ f b := hmono.injective.ne hab
  have h := hfg a b
  exact ⟨fun h1 => (h.2 ⟨hab, h1⟩).2, fun h1 => (h.1 ⟨hf', h1⟩).2⟩
