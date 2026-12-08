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
/-- In every ordinal-indexed sequence of simple graphs, some earlier graph
embeds as an induced subgraph into some later graph. -/
def Result : Prop :=
  ∀ G : Ordinal.{0} → Σ V : Type, SimpleGraph V,
    ∃ α β : Ordinal.{0}, α < β ∧ Nonempty (SimpleGraph.Embedding (G α).2 (G β).2)

-- @@ Proof
/-- Interpret a binary predicate as the unique relation symbol. -/
def relOf {M : Type} (R : M → M → Prop) {n : ℕ} (r : BinRel n) (xs : Fin n → M) : Prop :=
  match n, r, xs with
  | _, BinRel.rel, ys => R (ys 0) (ys 1)

/-- The `binLang`-structure given by a binary predicate. -/
def strOf {M : Type} (R : M → M → Prop) : binLang.Structure M where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := fun {_} r xs => relOf R r xs

/-- Graph adjacency on the left, reflexive well-order on the right, nothing across. -/
def markRel (V : Type) (G : SimpleGraph V) (o : Ordinal.{0}) :
    V ⊕ o.ToType → V ⊕ o.ToType → Prop
  | Sum.inl v, Sum.inl w => G.Adj v w
  | Sum.inr a, Sum.inr b => a ≤ b
  | _, _ => False

/-- The graph `G o` marked with a copy of the ordinal `o`. -/
def markedStr (G : Ordinal.{0} → Σ V : Type, SimpleGraph V) (o : Ordinal.{0}) : BinStr :=
  ⟨(G o).1 ⊕ o.ToType, strOf (markRel (G o).1 (G o).2 o)⟩

theorem relMap_marked (G : Ordinal.{0} → Σ V : Type, SimpleGraph V) (o : Ordinal.{0})
    (xs : Fin 2 → (markedStr G o).carrier) :
    FirstOrder.Language.Structure.RelMap (L := binLang) (n := 2) BinRel.rel xs ↔
      markRel (G o).1 (G o).2 o (xs 0) (xs 1) := Iff.rfl

/-- An injective map preserving and reflecting the relation. -/
def StrongHom (A B : BinStr) : Prop :=
  ∃ j : A.carrier → B.carrier, Function.Injective j ∧
    ∀ xs : Fin 2 → A.carrier,
      (FirstOrder.Language.Structure.RelMap (L := binLang) (n := 2) BinRel.rel (j ∘ xs) ↔
        FirstOrder.Language.Structure.RelMap (L := binLang) (n := 2) BinRel.rel xs)

theorem homRefl (A : BinStr) : StrongHom A A :=
  ⟨id, Function.injective_id, fun _ => Iff.rfl⟩

theorem homOfElem {A B : BinStr}
    (φ : FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) :
    StrongHom A B :=
  ⟨fun x => φ x, φ.injective, fun xs => φ.map_rel (n := 2) BinRel.rel xs⟩

theorem extract {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (o p : Ordinal.{0})
    (j : V ⊕ o.ToType → W ⊕ p.ToType) (hj : Function.Injective j)
    (hR : ∀ x y, markRel W H p (j x) (j y) ↔ markRel V G o x y) :
    o ≤ p ∧ Nonempty (SimpleGraph.Embedding G H) := by
  have hl : ∀ v : V, ∃ w : W, j (Sum.inl v) = Sum.inl w := by
    intro v
    have key := hR (Sum.inl v) (Sum.inl v)
    revert key
    generalize j (Sum.inl v) = s
    intro key
    cases s with
    | inl w => exact ⟨w, rfl⟩
    | inr b =>
      have hadj : G.Adj v v := key.1 (le_refl b)
      exact absurd rfl hadj.ne
  have hr : ∀ a : o.ToType, ∃ b : p.ToType, j (Sum.inr a) = Sum.inr b := by
    intro a
    have key := hR (Sum.inr a) (Sum.inr a)
    revert key
    generalize j (Sum.inr a) = s
    intro key
    cases s with
    | inl w =>
      have hadj : H.Adj w w := key.2 (le_refl a)
      exact absurd rfl hadj.ne
    | inr b => exact ⟨b, rfl⟩
  choose f hf using hl
  choose g hg using hr
  have finj : Function.Injective f := by
    intro a b hab
    have h1 : j (Sum.inl a) = j (Sum.inl b) := by rw [hf, hf, hab]
    exact Sum.inl_injective (hj h1)
  have fmap : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b := by
    intro a b
    have h := hR (Sum.inl a) (Sum.inl b)
    rw [hf, hf] at h
    exact h
  have ge : ∀ a b, g a ≤ g b ↔ a ≤ b := by
    intro a b
    have h := hR (Sum.inr a) (Sum.inr b)
    rw [hg, hg] at h
    exact h
  refine ⟨?_, ⟨{ toFun := f, inj' := finj, map_rel_iff' := fun {a b} => fmap a b }⟩⟩
  have e : o.ToType ↪o p.ToType := OrderEmbedding.ofMapLEIff g ge
  have hle : Ordinal.type (α := o.ToType) (· < ·) ≤ Ordinal.type (α := p.ToType) (· < ·) := by
    first
    | exact e.ltEmbedding.ordinal_type_le
    | exact Ordinal.type_le_iff'.2 ⟨e.ltEmbedding⟩
  first
  | (rwa [Ordinal.type_toType, Ordinal.type_toType] at hle)
  | (simpa using hle)

theorem homExtract {G : Ordinal.{0} → Σ V : Type, SimpleGraph V} {o p : Ordinal.{0}}
    (h : StrongHom (markedStr G o) (markedStr G p)) :
    o ≤ p ∧ Nonempty (SimpleGraph.Embedding (G o).2 (G p).2) := by
  obtain ⟨j, hj, hR⟩ := h
  refine extract (G o).2 (G p).2 o p j hj ?_
  intro x y
  exact hR ![x, y]

theorem markedStr_inj (G : Ordinal.{0} → Σ V : Type, SimpleGraph V) :
    Function.Injective (markedStr G) := by
  intro o p h
  have h1 : StrongHom (markedStr G o) (markedStr G p) := by
    rw [← h]; exact homRefl _
  have h2 : StrongHom (markedStr G p) (markedStr G o) := by
    rw [h]; exact homRefl _
  exact le_antisymm (homExtract h1).1 (homExtract h2).1

theorem main : Hypothesis → Result := by
  intro hV
  unfold Result
  intro G
  have hinj : Function.Injective (markedStr G) := markedStr_inj G
  have hns : ¬ Small.{0} (↥(Set.range (markedStr G))) := by
    intro hs
    have hso : Small.{0} Ordinal.{0} :=
      small_of_injective
        (f := fun o => (⟨markedStr G o, Set.mem_range_self o⟩ : Set.range (markedStr G)))
        (fun a b hab => hinj (congrArg Subtype.val hab))
    exact not_small_ordinal.{0, 0} hso
  obtain ⟨A, ⟨o, rfl⟩, B, ⟨p, rfl⟩, hAB, ⟨φ⟩⟩ := hV (Set.range (markedStr G)) hns
  have hop : o ≠ p := fun h => hAB (congrArg (markedStr G) h)
  obtain ⟨hle, hemb⟩ := homExtract (homOfElem φ)
  exact ⟨o, p, lt_of_le_of_ne hle hop, hemb⟩
