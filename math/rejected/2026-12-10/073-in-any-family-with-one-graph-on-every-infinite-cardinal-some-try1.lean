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
/-- For every assignment of a simple graph on a vertex set of size κ to each cardinal κ,
some graph on an infinite cardinal is an induced subgraph of the graph on a strictly
larger cardinal. -/
def Result : Prop :=
  ∀ G : (κ : Cardinal.{0}) → SimpleGraph κ.out,
    ∃ κ μ : Cardinal.{0}, Cardinal.aleph0 ≤ κ ∧ κ < μ ∧
      Nonempty (SimpleGraph.Embedding (G κ) (G μ))

-- @@ Proof
/-- Interpretation of the single binary relation symbol as graph adjacency. -/
def binRelMap {V : Type} (G : SimpleGraph V) : {n : ℕ} → BinRel n → (Fin n → V) → Prop
  | _, BinRel.rel, xs => G.Adj (xs 0) (xs 1)

/-- A simple graph as a structure in the language with one binary relation. -/
def graphStr {V : Type} (G : SimpleGraph V) : binLang.Structure V where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r xs => binRelMap G r xs

/-- The bundled structure attached to the graph chosen at cardinal κ. -/
def graphBin (G : (κ : Cardinal.{0}) → SimpleGraph κ.out) (κ : Cardinal.{0}) : BinStr :=
  ⟨κ.out, graphStr (G κ)⟩

theorem graphBin_inj (G : (κ : Cardinal.{0}) → SimpleGraph κ.out) {κ μ : Cardinal.{0}}
    (h : graphBin G κ = graphBin G μ) : κ = μ := by
  have hc : κ.out = μ.out := congrArg BinStr.carrier h
  calc κ = Cardinal.mk κ.out := (Cardinal.mk_out κ).symm
    _ = Cardinal.mk μ.out := congrArg Cardinal.mk hc
    _ = μ := Cardinal.mk_out μ

/-- The infinite cardinals. -/
def infCards : Set Cardinal.{0} := {κ | Cardinal.aleph0 ≤ κ}

theorem infCards_not_bdd : ¬ BddAbove infCards := by
  rintro ⟨b, hb⟩
  have h1 : Cardinal.aleph0 ≤ (2 : Cardinal.{0}) ^ max b Cardinal.aleph0 :=
    (le_max_right b Cardinal.aleph0).trans (Cardinal.cantor (max b Cardinal.aleph0)).le
  have h2 : (2 : Cardinal.{0}) ^ max b Cardinal.aleph0 ≤ b :=
    mem_upperBounds.mp hb ((2 : Cardinal.{0}) ^ max b Cardinal.aleph0) h1
  exact absurd ((le_max_left b Cardinal.aleph0).trans_lt
    (Cardinal.cantor (max b Cardinal.aleph0))) (not_lt.mpr h2)

theorem graphBin_not_small (G : (κ : Cardinal.{0}) → SimpleGraph κ.out) :
    ¬ Small.{0} ↥(graphBin G '' infCards) := by
  intro hs
  haveI := hs
  have hT : Small.{0} ↥infCards := by
    refine small_of_injective (f := fun t : ↥infCards =>
      (⟨graphBin G t.1, Set.mem_image_of_mem (graphBin G) t.2⟩ :
        ↥(graphBin G '' infCards))) ?_
    intro a b h
    apply Subtype.ext
    apply graphBin_inj G
    have h' := congrArg Subtype.val h
    exact h'
  haveI := hT
  exact infCards_not_bdd Cardinal.bddAbove_of_small

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro G
  obtain ⟨A, hA, B, hB, hne, ⟨f⟩⟩ := hyp (graphBin G '' infCards) (graphBin_not_small G)
  obtain ⟨κ, hκ, rfl⟩ := hA
  obtain ⟨μ, _, rfl⟩ := hB
  have hne' : κ ≠ μ := fun h => hne (congrArg (graphBin G) h)
  have hle : κ ≤ μ := by
    have h : Cardinal.mk κ.out ≤ Cardinal.mk μ.out :=
      Cardinal.mk_le_of_injective f.injective
    calc κ = Cardinal.mk κ.out := (Cardinal.mk_out κ).symm
      _ ≤ Cardinal.mk μ.out := h
      _ = μ := Cardinal.mk_out μ
  have key : ∀ x y : κ.out, (G μ).Adj (f x) (f y) ↔ (G κ).Adj x y := fun x y =>
    f.map_rel (BinRel.rel : binLang.Relations 2) ![x, y]
  exact ⟨κ, μ, hκ, lt_of_le_of_ne hle hne',
    ⟨{ toFun := fun x => f x
       inj' := fun a b h => f.injective h
       map_rel_iff' := fun {a b} => key a b }⟩⟩
