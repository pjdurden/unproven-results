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
  ∀ (I : Type 1), ¬ Small.{0} I → ∀ (V : I → Type) (G : ∀ i, SimpleGraph (V i)),
    ∃ i j, i ≠ j ∧ Nonempty (SimpleGraph.Embedding (G i) (G j))

-- @@ Proof
def adjRel {V : Type} (G : SimpleGraph V) : ∀ {n : ℕ}, BinRel n → (Fin n → V) → Prop
  | _, BinRel.rel, xs => G.Adj (xs 0) (xs 1)

def graphStr {V : Type} (G : SimpleGraph V) : binLang.Structure V where
  funMap := fun {_} f _ => Empty.elim (f : Empty)
  RelMap := fun {n} r xs => adjRel G (r : BinRel n) xs

def toBinStr {V : Type} (G : SimpleGraph V) : BinStr := ⟨V, graphStr G⟩

theorem embedding_of_elem {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : FirstOrder.Language.ElementaryEmbedding binLang
      (toBinStr G).carrier (toBinStr H).carrier) :
    Nonempty (SimpleGraph.Embedding G H) := by
  refine ⟨⟨⟨fun a => f a, fun a b hab => f.injective hab⟩, ?_⟩⟩
  intro a b
  have h := f.map_rel (BinRel.rel : binLang.Relations 2) ![a, b]
  change H.Adj ((f ∘ ![a, b]) 0) ((f ∘ ![a, b]) 1) ↔ G.Adj (![a, b] 0) (![a, b] 1) at h
  simp at h
  exact h

theorem elem_of_eq {A B : BinStr} (h : A = B) :
    Nonempty (FirstOrder.Language.ElementaryEmbedding binLang A.carrier B.carrier) := by
  subst h
  refine ⟨⟨id, ?_⟩⟩
  intro n φ x
  exact Iff.rfl

theorem main : Hypothesis → Result := by
  intro hyp I hI V G
  unfold Hypothesis at hyp
  let F : I → BinStr := fun i => toBinStr (G i)
  by_cases hinj : Function.Injective F
  · have hS : ¬ Small.{0} (↥(Set.range F)) := by
      intro hs
      apply hI
      exact small_of_injective (f := fun i => (⟨F i, i, rfl⟩ : Set.range F))
        (fun a b h => hinj (congrArg Subtype.val h))
    obtain ⟨A, ⟨i, rfl⟩, B, ⟨j, rfl⟩, hne, ⟨f⟩⟩ := hyp (Set.range F) hS
    exact ⟨i, j, fun h => hne (congrArg F h), embedding_of_elem (G i) (G j) f⟩
  · have hex : ∃ i j, F i = F j ∧ i ≠ j := by
      by_contra hcon
      apply hinj
      intro i j hij
      by_contra hne
      exact hcon ⟨i, j, hij, hne⟩
    obtain ⟨i, j, hij, hne⟩ := hex
    obtain ⟨f⟩ := elem_of_eq hij
    exact ⟨i, j, hne, embedding_of_elem (G i) (G j) f⟩
