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
/-- Every ordinal-indexed family of simple graphs contains two distinct indices
such that the first graph is an induced subgraph of the second. -/
def Result : Prop :=
  ∀ (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)),
    ∃ α β : Ordinal.{0}, α ≠ β ∧ Nonempty (SimpleGraph.Embedding (G α) (G β))

-- @@ Proof
def relOf {V : Type} (G : SimpleGraph V) (n : ℕ) (r : BinRel n) (xs : Fin n → V) : Prop :=
  match n, r, xs with
  | _, BinRel.rel, xs => G.Adj (xs 0) (xs 1)

def grStr {V : Type} (G : SimpleGraph V) : binLang.Structure V where
  funMap := fun f _ => Empty.elim f
  RelMap := fun {n} r xs => relOf G n r xs

def grBin (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (α : Ordinal.{0}) : BinStr :=
  ⟨V α, grStr (G α)⟩

def toGraphEmb (V : Ordinal.{0} → Type) (G : ∀ α, SimpleGraph (V α)) (α β : Ordinal.{0})
    (φ : FirstOrder.Language.ElementaryEmbedding binLang
      (grBin V G α).carrier (grBin V G β).carrier) :
    SimpleGraph.Embedding (G α) (G β) where
  toFun := fun x => φ.toEmbedding x
  inj' := φ.toEmbedding.injective
  map_rel_iff' := by
    intro a b
    have h := φ.toEmbedding.map_rel (BinRel.rel : binLang.Relations 2) ![a, b]
    exact h

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro V G
  classical
  by_cases hinj : Function.Injective (grBin V G)
  · have hns : ¬ Small.{0} (↥(Set.range (grBin V G))) := by
      intro hs
      haveI := hs
      apply not_small_ordinal.{0, 0}
      exact small_of_injective
        (f := fun α => (⟨grBin V G α, Set.mem_range_self α⟩ : Set.range (grBin V G)))
        (fun a b h => hinj (congrArg Subtype.val h))
    obtain ⟨A, ⟨α, rfl⟩, B, ⟨β, rfl⟩, hne, ⟨φ⟩⟩ := hyp _ hns
    refine ⟨α, β, ?_, ⟨toGraphEmb V G α β φ⟩⟩
    rintro rfl
    exact hne rfl
  · obtain ⟨α, β, hab, hne⟩ : ∃ a b, grBin V G a = grBin V G b ∧ a ≠ b := by
      by_contra hc
      push_neg at hc
      exact hinj (fun a b h => hc a b h)
    refine ⟨α, β, hne, ⟨toGraphEmb V G α β ?_⟩⟩
    rw [← hab]
    all_goals exact FirstOrder.Language.ElementaryEmbedding.refl binLang _
