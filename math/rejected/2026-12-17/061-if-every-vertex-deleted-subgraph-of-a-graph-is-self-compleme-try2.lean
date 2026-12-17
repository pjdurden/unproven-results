-- @@ Hyp
/-- Two graphs are *hypomorphic* when some bijection `σ` between their vertex sets
makes the vertex-deleted subgraph `G - v` isomorphic to `H - σ v` for every vertex `v`.
That is the same as saying their decks (the multisets of isomorphism classes of
one-vertex-deleted subgraphs) are equal. -/
def Hypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ σ : V ≃ W, ∀ v : V,
    Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set W))

/-- Reconstruction conjecture (Kelly–Ulam): a finite simple graph with at least 3 vertices
is determined up to isomorphism by its deck. -/
def Hypothesis : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Fintype.card V →
    Hypomorphic G H →
    Nonempty (G ≃g H)

-- @@ Stmt
/-- A finite graph on at least 3 vertices all of whose vertex-deleted subgraphs are
self-complementary is itself self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    (∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)

-- @@ Proof
/-- Complement commutes with taking induced subgraphs. -/
lemma induce_compl {V : Type} (G : SimpleGraph V) (s : Set V) :
    (Gᶜ).induce s = (G.induce s)ᶜ := by
  ext a b
  simp only [SimpleGraph.induce, SimpleGraph.comap_adj, SimpleGraph.compl_adj,
    Function.Embedding.coe_subtype, ne_eq, Subtype.ext_iff]

theorem main : Hypothesis → Result := by
  intro hyp V _ G hV hcards
  apply hyp V V G Gᶜ hV
  refine ⟨Equiv.refl V, fun v => ?_⟩
  show Nonempty (G.induce ({v}ᶜ : Set V) ≃g (Gᶜ).induce ({v}ᶜ : Set V))
  obtain ⟨e⟩ := hcards v
  rw [induce_compl]
  exact ⟨e⟩
