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
  ∀ (V : Ordinal.{0} → Type) (G : ∀ o, SimpleGraph (V o)),
    ∃ α β : Ordinal.{0}, α < β ∧ Nonempty (G α ↪g G β)

-- @@ Proof
def binRelMap {M : Type} (R : M → M → Prop) : (n : ℕ) → BinRel n → (Fin n → M) → Prop
  | _, BinRel.rel, xs => R (xs 0) (xs 1)

def mkStr {M : Type} (R : M → M → Prop) : binLang.Structure M where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {n} r xs => binRelMap R n r xs

def gadgetRel {V : Type} (G : SimpleGraph V) (o : Ordinal.{0}) :
    V ⊕ o.ToType → V ⊕ o.ToType → Prop
  | Sum.inl x, Sum.inl y => G.Adj x y
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr a, Sum.inr b => a ≤ b

def gadget {V : Type} (G : SimpleGraph V) (o : Ordinal.{0}) : BinStr where
  carrier := V ⊕ o.ToType
  str := mkStr (gadgetRel G o)

def gadgetFam (V : Ordinal.{0} → Type) (G : ∀ o, SimpleGraph (V o)) (o : Ordinal.{0}) :
    BinStr :=
  gadget (G o) o

lemma gadget_rel {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {α β : Ordinal.{0}}
    (e : binLang.Embedding (gadget G α).carrier (gadget H β).carrier)
    (a b : (gadget G α).carrier) :
    gadgetRel H β (e a) (e b) ↔ gadgetRel G α a b :=
  e.map_rel (BinRel.rel : binLang.Relations 2) ![a, b]

lemma inr_of_loop {V : Type} {G : SimpleGraph V} {o : Ordinal.{0}} (p : V ⊕ o.ToType)
    (h : gadgetRel G o p p) : ∃ b, p = Sum.inr b := by
  cases p with
  | inl x =>
    first
    | exact (G.irrefl h).elim
    | exact (G.loopless.irrefl x h).elim
    | simp [gadgetRel] at h
  | inr b => exact ⟨b, rfl⟩

lemma inl_of_noloop {V : Type} {G : SimpleGraph V} {o : Ordinal.{0}} (p : V ⊕ o.ToType)
    (h : ¬ gadgetRel G o p p) : ∃ x, p = Sum.inl x := by
  cases p with
  | inl x => exact ⟨x, rfl⟩
  | inr b => exact (h (le_refl b)).elim

lemma gadget_key {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (α β : Ordinal.{0})
    (e : binLang.Embedding (gadget G α).carrier (gadget H β).carrier) :
    α ≤ β ∧ Nonempty (G ↪g H) := by
  have hr := gadget_rel e
  choose g hg using fun a : α.ToType =>
    inr_of_loop (G := H) (e (Sum.inr a)) ((hr (Sum.inr a) (Sum.inr a)).2 (le_refl a))
  choose f hf using fun x : V =>
    inl_of_noloop (G := H) (e (Sum.inl x))
      (fun h => by
        have h' : G.Adj x x := (hr (Sum.inl x) (Sum.inl x)).1 h
        first
        | exact G.irrefl h'
        | exact G.loopless.irrefl x h')
  have hg' : ∀ a b, g a ≤ g b ↔ a ≤ b := by
    intro a b
    have h := hr (Sum.inr a) (Sum.inr b)
    rw [hg a, hg b] at h
    all_goals exact h
  have hf' : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y := by
    intro x y
    have h := hr (Sum.inl x) (Sum.inl y)
    rw [hf x, hf y] at h
    all_goals exact h
  have hfi : Function.Injective f := by
    intro x y hxy
    have h1 : e (Sum.inl x) = e (Sum.inl y) := by rw [hf x, hf y, hxy]
    have h2 := e.injective h1
    first
    | exact Sum.inl_injective h2
    | exact Sum.inl.inj h2
    | simpa using h2
  have hle : α ≤ β := by
    let emb : α.ToType ↪o β.ToType := OrderEmbedding.ofMapLEIff g hg'
    have h : Ordinal.type ((· < ·) : α.ToType → α.ToType → Prop) ≤
        Ordinal.type ((· < ·) : β.ToType → β.ToType → Prop) := by
      first
      | exact emb.ltEmbedding.ordinal_type_le
      | exact Ordinal.type_le_iff'.2 ⟨emb.ltEmbedding⟩
    have ea : Ordinal.type ((· < ·) : α.ToType → α.ToType → Prop) = α := by
      first | exact Ordinal.type_toType α | simp
    have eb : Ordinal.type ((· < ·) : β.ToType → β.ToType → Prop) = β := by
      first | exact Ordinal.type_toType β | simp
    exact ea.symm.trans_le (h.trans_eq eb)
  exact ⟨hle, ⟨⟨⟨f, hfi⟩, fun {a b} => hf' a b⟩⟩⟩

lemma emb_of_eq {A B : BinStr} (h : A = B) :
    Nonempty (binLang.Embedding A.carrier B.carrier) := by
  subst h
  exact ⟨FirstOrder.Language.Embedding.refl binLang A.carrier⟩

lemma ord_not_small : ¬ Small.{0} Ordinal.{0} := by
  intro h
  have hs : Small.{0} (Set.univ : Set Ordinal.{0}) :=
    small_of_surjective
      (f := fun o : Ordinal.{0} => (⟨o, Set.mem_univ o⟩ : (Set.univ : Set Ordinal.{0})))
      (fun x => ⟨x.1, rfl⟩)
  have hbdd : BddAbove (Set.univ : Set Ordinal.{0}) := by
    first
    | exact Ordinal.bddAbove_of_small (Set.univ : Set Ordinal.{0})
    | exact Ordinal.bddAbove_iff_small.2 hs
  obtain ⟨b, hb⟩ := hbdd
  exact absurd (hb (Set.mem_univ (Order.succ b))) (not_le.mpr (Order.lt_succ b))

theorem main : Hypothesis → Result := by
  intro hyp V G
  have hinj : Function.Injective (gadgetFam V G) := by
    intro a b h
    obtain ⟨e1⟩ := emb_of_eq h
    obtain ⟨e2⟩ := emb_of_eq h.symm
    exact le_antisymm (gadget_key (G a) (G b) a b e1).1 (gadget_key (G b) (G a) b a e2).1
  have hns : ¬ Small.{0} (Set.range (gadgetFam V G)) := by
    intro hs
    apply ord_not_small
    exact small_of_injective
      (f := fun o => (⟨gadgetFam V G o, Set.mem_range_self o⟩ : Set.range (gadgetFam V G)))
      (fun a b h => hinj (congrArg Subtype.val h))
  obtain ⟨A, ⟨α, rfl⟩, B, ⟨β, rfl⟩, hne, ⟨e⟩⟩ := hyp (Set.range (gadgetFam V G)) hns
  obtain ⟨hle, hemb⟩ := gadget_key (G α) (G β) α β e.toEmbedding
  refine ⟨α, β, lt_of_le_of_ne hle ?_, hemb⟩
  intro hab
  subst hab
  exact hne rfl
