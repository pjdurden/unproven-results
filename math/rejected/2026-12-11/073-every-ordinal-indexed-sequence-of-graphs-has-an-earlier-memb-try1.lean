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
/-- Every ordinal-indexed family of simple graphs (one graph per ordinal, each on a
set-sized vertex type) contains an earlier graph that embeds, as an induced subgraph,
into a later one. -/
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)),
    ∃ α β : Ordinal.{0}, α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β))

-- @@ Proof
open Ordinal

/-- The binary relation of a `binLang`-structure, as a two-place predicate. -/
def R2 {M : Type} [binLang.Structure M] (x y : M) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := binLang)
    (BinRel.rel : binLang.Relations 2) ![x, y]

lemma R2_map {M N : Type} [binLang.Structure M] [binLang.Structure N]
    (φ : FirstOrder.Language.ElementaryEmbedding binLang M N) (x y : M) :
    R2 (φ x) (φ y) ↔ R2 x y := by
  unfold R2
  have h : (⇑φ ∘ ![x, y]) = ![φ x, φ y] := by
    funext i
    fin_cases i <;> first | rfl | simp
  rw [← h]
  first
    | exact φ.map_rel _ _
    | exact φ.toEmbedding.map_rel _ _

lemma elem_good {M N : Type} [binLang.Structure M] [binLang.Structure N]
    (φ : FirstOrder.Language.ElementaryEmbedding binLang M N) :
    Function.Injective φ ∧ ∀ x y, R2 (φ x) (φ y) ↔ R2 x y := by
  refine ⟨?_, fun x y => R2_map φ x y⟩
  first
    | exact φ.injective
    | exact φ.toEmbedding.injective

lemma eq_good (A B : BinStr) (h : A = B) :
    ∃ e : A.carrier → B.carrier, Function.Injective e ∧ ∀ x y, R2 (e x) (e y) ↔ R2 x y := by
  subst h
  exact ⟨id, Function.injective_id, fun _ _ => Iff.rfl⟩

/-- The coding relation: the well-order of `α` on the left, the graph on the right. -/
def CRel (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (α : Ordinal.{0}) :
    Ordinal.ToType α ⊕ V α → Ordinal.ToType α ⊕ V α → Prop
  | Sum.inl a, Sum.inl b => a ≤ b
  | Sum.inr u, Sum.inr v => (G α).Adj u v
  | _, _ => False

def CRelMap (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (α : Ordinal.{0}) :
    (n : ℕ) → (Fin n → (Ordinal.ToType α ⊕ V α)) → Prop
  | 2, xs => CRel V G α (xs 0) (xs 1)
  | _, _ => False

def codeStr (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (α : Ordinal.{0}) :
    binLang.Structure (Ordinal.ToType α ⊕ V α) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun _ xs => CRelMap V G α _ xs

def codeB (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (α : Ordinal.{0}) :
    BinStr :=
  ⟨Ordinal.ToType α ⊕ V α, codeStr V G α⟩

lemma key (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) {α β : Ordinal.{0}}
    (e : Ordinal.ToType α ⊕ V α → Ordinal.ToType β ⊕ V β) (he : Function.Injective e)
    (hr' : ∀ x y, CRel V G β (e x) (e y) ↔ CRel V G α x y) :
    α ≤ β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β)) := by
  have hl : ∀ a : Ordinal.ToType α, ∃ b, e (Sum.inl a) = Sum.inl b := by
    intro a
    rcases h : e (Sum.inl a) with b | v
    · exact ⟨b, rfl⟩
    · exfalso
      have := (hr' (Sum.inl a) (Sum.inl a)).2 (le_refl a)
      rw [h] at this
      exact (G β).irrefl this
  have hrt : ∀ u : V α, ∃ w, e (Sum.inr u) = Sum.inr w := by
    intro u
    rcases h : e (Sum.inr u) with b | w
    · exfalso
      have : CRel V G α (Sum.inr u) (Sum.inr u) :=
        (hr' (Sum.inr u) (Sum.inr u)).1 (by rw [h] <;> exact le_refl b)
      exact (G α).irrefl this
    · exact ⟨w, rfl⟩
  choose g hg using hl
  choose k hk using hrt
  have hle : ∀ a a', g a ≤ g a' ↔ a ≤ a' := by
    intro a a'
    have := hr' (Sum.inl a) (Sum.inl a')
    rw [hg, hg] at this
    exact this
  have hadj : ∀ u u', (G β).Adj (k u) (k u') ↔ (G α).Adj u u' := by
    intro u u'
    have := hr' (Sum.inr u) (Sum.inr u')
    rw [hk, hk] at this
    exact this
  have hkinj : Function.Injective k := by
    intro u u' h
    have : e (Sum.inr u) = e (Sum.inr u') := by rw [hk, hk, h]
    exact Sum.inr_injective (he this)
  let f : Ordinal.ToType α ↪o Ordinal.ToType β := OrderEmbedding.ofMapLEIff g hle
  refine ⟨?_, ⟨⟨⟨k, hkinj⟩, @fun a b => hadj a b⟩⟩⟩
  have h1 := Ordinal.type_le_iff'.2 ⟨f.ltEmbedding⟩
  simpa using h1

theorem main : Hypothesis → Result := by
  intro H V G
  have eqmap : ∀ α β, codeB V G α = codeB V G β → α ≤ β := by
    intro α β h
    obtain ⟨e, he, hr⟩ := eq_good _ _ h
    exact (key V G e he (fun x y => hr x y)).1
  have hinj : Function.Injective (codeB V G) :=
    fun α β h => le_antisymm (eqmap α β h) (eqmap β α h.symm)
  have hns : ¬ Small.{0} (Set.range (codeB V G)) := by
    intro hs
    have : Small.{0} Ordinal.{0} :=
      small_of_injective (f := fun α => (⟨codeB V G α, α, rfl⟩ : Set.range (codeB V G)))
        (fun a b h => hinj (congrArg Subtype.val h))
    exact not_small_ordinal this
  obtain ⟨A, ⟨α, rfl⟩, B, ⟨β, rfl⟩, hAB, ⟨φ⟩⟩ := H (Set.range (codeB V G)) hns
  have hne : α ≠ β := fun h => hAB (by rw [h])
  obtain ⟨he, hr⟩ := elem_good φ
  obtain ⟨hle, hG⟩ := key V G (⇑φ) he (fun x y => hr x y)
  exact ⟨α, β, lt_of_le_of_ne hle hne, hG⟩
