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
/-- For every ordinal-indexed family of simple graphs and every ordinal `γ`, some
member at an index `α ≥ γ` embeds as an induced subgraph into a member at a later index. -/
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (γ : Ordinal.{0}),
    ∃ α β : Ordinal.{0}, γ ≤ α ∧ α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β))

-- @@ Proof
open FirstOrder FirstOrder.Language

section Coding
variable (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α))

/-- The coding relation: adjacency on the graph part, `≤` on the ordinal part. -/
def codeRel (α : Ordinal.{0}) : V α ⊕ α.ToType → V α ⊕ α.ToType → Prop
  | .inl v, .inl w => (G α).Adj v w
  | .inr x, .inr y => x ≤ y
  | _, _ => False

def codeStr (α : Ordinal.{0}) : binLang.Structure (V α ⊕ α.ToType) where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := fun {_} r x =>
    BinRel.casesOn (motive := fun n _ => (Fin n → V α ⊕ α.ToType) → Prop) r
      (fun y => codeRel V G α (y 0) (y 1)) x

def code (α : Ordinal.{0}) : BinStr := ⟨V α ⊕ α.ToType, codeStr V G α⟩

def emb' {α β : Ordinal.{0}}
    (φ : ElementaryEmbedding binLang (code V G α).carrier (code V G β).carrier) :
    V α ⊕ α.ToType → V β ⊕ β.ToType := fun a => φ a

lemma emb'_inj {α β : Ordinal.{0}}
    (φ : ElementaryEmbedding binLang (code V G α).carrier (code V G β).carrier) :
    Function.Injective (emb' V G φ) := fun _ _ h => φ.injective h

lemma code_rel {α β : Ordinal.{0}}
    (φ : ElementaryEmbedding binLang (code V G α).carrier (code V G β).carrier)
    (a b : V α ⊕ α.ToType) :
    codeRel V G β (emb' V G φ a) (emb' V G φ b) ↔ codeRel V G α a b := by
  have h := φ.map_rel (BinRel.rel : binLang.Relations 2) ![a, b]
  first
    | exact h
    | simpa [emb', Function.comp] using h

lemma adj_irrefl {α : Ordinal.{0}} (w : V α) (h : (G α).Adj w w) : False := by
  first
    | exact (G α).irrefl h
    | exact (G α).loopless.irrefl w h
    | exact h.ne rfl

lemma code_inr {α β : Ordinal.{0}}
    (φ : ElementaryEmbedding binLang (code V G α).carrier (code V G β).carrier)
    (x : α.ToType) : ∃ y : β.ToType, emb' V G φ (Sum.inr x) = Sum.inr y := by
  have h := (code_rel V G φ (Sum.inr x) (Sum.inr x)).2
    (show codeRel V G α (Sum.inr x) (Sum.inr x) from le_refl x)
  rcases hφ : emb' V G φ (Sum.inr x) with w | y
  · rw [hφ] at h
    exact (adj_irrefl V G w h).elim
  · exact ⟨y, rfl⟩

lemma code_inl {α β : Ordinal.{0}}
    (φ : ElementaryEmbedding binLang (code V G α).carrier (code V G β).carrier)
    (v : V α) : ∃ w : V β, emb' V G φ (Sum.inl v) = Sum.inl w := by
  rcases hφ : emb' V G φ (Sum.inl v) with w | y
  · exact ⟨w, rfl⟩
  · have h := (code_rel V G φ (Sum.inl v) (Sum.inl v)).1
      (by rw [hφ]; exact (le_refl y : y ≤ y))
    exact (adj_irrefl V G v h).elim

lemma code_le {α β : Ordinal.{0}}
    (φ : ElementaryEmbedding binLang (code V G α).carrier (code V G β).carrier) :
    α ≤ β := by
  choose f hf using code_inr V G φ
  have hle : ∀ x y, f x ≤ f y ↔ x ≤ y := by
    intro x y
    have h := code_rel V G φ (Sum.inr x) (Sum.inr y)
    rw [hf x, hf y] at h
    exact h
  let e : α.ToType ↪o β.ToType := OrderEmbedding.ofMapLEIff f hle
  calc α = _ := (Ordinal.type_toType α).symm
    _ ≤ _ := Ordinal.type_le_iff'.2 ⟨e.ltEmbedding⟩
    _ = β := Ordinal.type_toType β

lemma code_graph {α β : Ordinal.{0}}
    (φ : ElementaryEmbedding binLang (code V G α).carrier (code V G β).carrier) :
    Nonempty (SimpleGraph.Embedding (G α) (G β)) := by
  choose g hg using code_inl V G φ
  have hadj : ∀ v w, (G β).Adj (g v) (g w) ↔ (G α).Adj v w := by
    intro v w
    have h := code_rel V G φ (Sum.inl v) (Sum.inl w)
    rw [hg v, hg w] at h
    exact h
  have hinj : Function.Injective g := by
    intro v w hvw
    have h : emb' V G φ (Sum.inl v) = emb' V G φ (Sum.inl w) := by
      rw [hg v, hg w, hvw]
    exact Sum.inl_injective (emb'_inj V G φ h)
  exact ⟨{ toFun := g, inj' := hinj, map_rel_iff' := fun {v w} => hadj v w }⟩

lemma emb_of_eq {A B : BinStr} (h : A = B) :
    Nonempty (ElementaryEmbedding binLang A.carrier B.carrier) := by
  subst h
  first
    | exact ⟨⟨id, fun _ _ _ => Iff.rfl⟩⟩
    | exact ⟨ElementaryEmbedding.refl _ _⟩

lemma code_injective : Function.Injective (code V G) := by
  intro α β h
  obtain ⟨φ⟩ := emb_of_eq h
  obtain ⟨ψ⟩ := emb_of_eq h.symm
  exact le_antisymm (code_le V G φ) (code_le V G ψ)

lemma core (hyp : Hypothesis) :
    ∃ α β : Ordinal.{0}, α < β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β)) := by
  have hS : ¬ Small.{0} ↥(Set.range (code V G)) := by
    intro hsmall
    have hinj : Function.Injective
        (fun α : Ordinal.{0} => (⟨code V G α, α, rfl⟩ : ↥(Set.range (code V G)))) := by
      intro α β h
      exact code_injective V G (congrArg Subtype.val h)
    have hO : Small.{0} Ordinal.{0} := small_of_injective hinj
    first
      | exact not_small_ordinal.{0, 0} hO
      | exact Ordinal.not_small_ordinal.{0, 0} hO
  obtain ⟨A, ⟨α, rfl⟩, B, ⟨β, rfl⟩, hne, ⟨φ⟩⟩ := hyp _ hS
  refine ⟨α, β, lt_of_le_of_ne (code_le V G φ) ?_, code_graph V G φ⟩
  rintro rfl
  exact hne rfl

end Coding

theorem main : Hypothesis → Result := by
  intro hyp V G γ
  obtain ⟨α, β, hlt, he⟩ := core (fun a => V (γ + a)) (fun a => G (γ + a)) hyp
  refine ⟨γ + α, γ + β, ?_, ?_, he⟩
  · first
      | exact Ordinal.le_add_right γ α
      | exact le_self_add
      | simp
  · first
      | exact (Ordinal.add_lt_add_iff_left γ).2 hlt
      | exact add_lt_add_left hlt γ
      | simpa using hlt
