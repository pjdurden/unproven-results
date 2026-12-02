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
  ∀ (V : Ordinal.{0} → Type) (G : ∀ o, SimpleGraph (V o)) (γ : Ordinal.{0}),
    ∃ α β : Ordinal.{0}, γ ≤ α ∧ γ ≤ β ∧ α ≠ β ∧
      Nonempty (SimpleGraph.Embedding (G α) (G β))

-- @@ Proof
/-- The binary structure attached to a simple graph. -/
def graphStr {W : Type} (H : SimpleGraph W) : binLang.Structure W where
  funMap := fun {_} f => Empty.elim (f : Empty)
  RelMap := fun {n} r x =>
    BinRel.rec (motive := fun m _ => (Fin m → W) → Prop)
      (fun y => H.Adj (y 0) (y 1)) (r : BinRel n) x

/-- The ordinal-indexed family of graphs, as binary structures. -/
def famStr (V : Ordinal.{0} → Type) (G : ∀ o, SimpleGraph (V o)) (o : Ordinal.{0}) :
    BinStr :=
  ⟨V o, graphStr (G o)⟩

lemma emb_of_elem {W W' : Type} (H : SimpleGraph W) (H' : SimpleGraph W')
    (φ : @FirstOrder.Language.ElementaryEmbedding binLang W W' (graphStr H) (graphStr H')) :
    Nonempty (SimpleGraph.Embedding H H') := by
  letI : binLang.Structure W := graphStr H
  letI : binLang.Structure W' := graphStr H'
  refine ⟨{ toFun := fun x => φ x, inj' := ?_, map_rel_iff' := ?_ }⟩
  · first
      | exact φ.injective
      | exact φ.toEmbedding.injective
  · intro a b
    exact φ.map_rel (BinRel.rel : binLang.Relations 2) ![a, b]

theorem main : Hypothesis → Result := by
  intro hyp V G γ
  have key : ∃ α β : Ordinal.{0}, γ ≤ α ∧ γ ≤ β ∧ α ≠ β ∧
      Nonempty (FirstOrder.Language.ElementaryEmbedding binLang
        (famStr V G α).carrier (famStr V G β).carrier) := by
    by_cases hinj : Set.InjOn (famStr V G) (Set.Ici γ)
    · have hns : ¬ Small.{0} (famStr V G '' Set.Ici γ) := by
        intro hs
        have h1 : Small.{0} (Set.Ici γ) := by
          refine small_of_injective
            (f := fun x : Set.Ici γ =>
              (⟨famStr V G x.1, ⟨x.1, x.2, rfl⟩⟩ : famStr V G '' Set.Ici γ)) ?_
          intro x y hxy
          apply Subtype.ext
          exact hinj x.2 y.2 (congrArg Subtype.val hxy)
        have h2 : Small.{0} Ordinal.{0} := by
          refine small_of_injective
            (f := fun δ : Ordinal.{0} =>
              (⟨γ + δ, Set.mem_Ici.mpr (by
                first
                  | exact Ordinal.le_add_right γ δ
                  | exact le_self_add
                  | simp)⟩ : Set.Ici γ)) ?_
          intro x y hxy
          have h3 := congrArg Subtype.val hxy
          first
            | exact (Ordinal.add_left_cancel γ).mp h3
            | simpa using h3
            | exact add_left_cancel h3
        first
          | exact not_small_ordinal.{0, 0} h2
          | exact Ordinal.not_small_ordinal.{0, 0} h2
      obtain ⟨A, hA, B, hB, hAB, hE⟩ := hyp _ hns
      obtain ⟨α, hα, rfl⟩ := hA
      obtain ⟨β, hβ, rfl⟩ := hB
      refine ⟨α, β, Set.mem_Ici.mp hα, Set.mem_Ici.mp hβ, ?_, hE⟩
      rintro rfl
      exact hAB rfl
    · have hex : ∃ α ∈ Set.Ici γ, ∃ β ∈ Set.Ici γ,
          famStr V G α = famStr V G β ∧ α ≠ β := by
        by_contra hcon
        apply hinj
        intro a ha b hb hab
        by_contra hne
        exact hcon ⟨a, ha, b, hb, hab, hne⟩
      obtain ⟨α, hα, β, hβ, hFeq, hne⟩ := hex
      refine ⟨α, β, Set.mem_Ici.mp hα, Set.mem_Ici.mp hβ, hne, ?_⟩
      rw [← hFeq]
      first
        | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl binLang _⟩
        | exact ⟨FirstOrder.Language.ElementaryEmbedding.refl _ _⟩
        | exact ⟨default⟩
  obtain ⟨α, β, h1, h2, h3, ⟨e⟩⟩ := key
  exact ⟨α, β, h1, h2, h3, emb_of_elem (G α) (G β) e⟩
