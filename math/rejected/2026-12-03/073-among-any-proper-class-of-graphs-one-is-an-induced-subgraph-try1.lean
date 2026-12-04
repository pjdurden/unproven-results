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
/-- Interpretation of the single binary relation symbol by a graph's adjacency. -/
def relOf {V : Type} (G : SimpleGraph V) : ∀ {n : ℕ}, BinRel n → (Fin n → V) → Prop
  | _, BinRel.rel, xs => G.Adj (xs 0) (xs 1)

/-- A graph viewed as a binary-relation structure. -/
def toBin (p : Σ V : Type, SimpleGraph V) : BinStr where
  carrier := p.1
  str :=
    { funMap := fun f => Empty.elim f
      RelMap := fun r xs => relOf p.2 r xs }

/-- Any proper class of simple graphs contains two distinct graphs, one of which
is an induced subgraph of the other. -/
def Result : Prop :=
  ∀ S : Set (Σ V : Type, SimpleGraph V), ¬ Small.{0} (↥S) →
    ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ Nonempty (SimpleGraph.Embedding A.2 B.2)

-- @@ Proof
/-- Recover a graph from a binary-relation structure (symmetrize, drop loops). -/
def ofBin (A : BinStr) : Σ V : Type, SimpleGraph V :=
  ⟨A.carrier, SimpleGraph.fromRel fun a b =>
    FirstOrder.Language.Structure.RelMap (L := binLang)
      (BinRel.rel : binLang.Relations 2) ![a, b]⟩

theorem fromRel_adj_self {V : Type} (G : SimpleGraph V) :
    (SimpleGraph.fromRel fun x y : V => G.Adj x y) = G := by
  ext a b
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨h.ne, Or.inl h⟩

theorem ofBin_toBin (p : Σ V : Type, SimpleGraph V) : ofBin (toBin p) = p := by
  obtain ⟨V, G⟩ := p
  show (⟨V, SimpleGraph.fromRel fun x y : V => G.Adj x y⟩ : Σ V : Type, SimpleGraph V)
    = ⟨V, G⟩
  rw [fromRel_adj_self]

/-- An elementary embedding of the associated structures is an induced graph embedding. -/
def embOf {p q : Σ V : Type, SimpleGraph V}
    (f : FirstOrder.Language.ElementaryEmbedding binLang (toBin p).carrier (toBin q).carrier) :
    SimpleGraph.Embedding p.2 q.2 where
  toFun := fun x => f x
  inj' := f.injective
  map_rel_iff' := by
    intro a b
    have key := f.map_rel (BinRel.rel : binLang.Relations 2) ![a, b]
    exact key

theorem main : Hypothesis → Result := by
  intro h S hS
  have hT : ¬ Small.{0} ↥(toBin '' S) := by
    intro hsm
    apply hS
    have hinj : Function.Injective
        (fun x : ↥S => (⟨toBin x.1, Set.mem_image_of_mem toBin x.2⟩ : ↥(toBin '' S))) := by
      intro x y hxy
      apply Subtype.ext
      have h1 : ofBin (toBin x.1) = ofBin (toBin y.1) :=
        congrArg (fun z : ↥(toBin '' S) => ofBin z.1) hxy
      rwa [ofBin_toBin, ofBin_toBin] at h1
    haveI := hsm
    exact small_of_injective hinj
  obtain ⟨A, hA, B, hB, hAB, ⟨f⟩⟩ := h _ hT
  obtain ⟨p, hp, rfl⟩ := hA
  obtain ⟨q, hq, rfl⟩ := hB
  exact ⟨p, hp, q, hq, fun hpq => hAB (congrArg toBin hpq), ⟨embOf f⟩⟩
