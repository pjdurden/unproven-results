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
/-- The deck of `G` is self-complementary: some permutation `σ` of the vertices makes
each card `G - v` isomorphic to the complement of the card `G - σ v`. -/
def DeckSelfComplementary {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ σ : V ≃ V, ∀ v : V,
    Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({σ v}ᶜ : Set V))ᶜ)

/-- Every finite graph on at least 3 vertices with a self-complementary deck is
self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    DeckSelfComplementary G →
    Nonempty (G ≃g Gᶜ)

-- @@ Proof
/-- Complement commutes with taking induced subgraphs. -/
def inducedComplIso {V : Type} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ ≃g Gᶜ.induce s :=
  { toEquiv := Equiv.refl _,
    map_rel_iff' := fun {a b} => by
      show ((a : V) ≠ (b : V) ∧ ¬ G.Adj a b) ↔ (a ≠ b ∧ ¬ G.Adj a b)
      exact and_congr (not_congr Subtype.coe_inj) Iff.rfl }

theorem main : Hypothesis → Result := by
  intro hyp V _ G hcard hd
  obtain ⟨σ, hσ⟩ := hd
  apply hyp V V G Gᶜ hcard
  refine ⟨σ, fun v => ?_⟩
  obtain ⟨e⟩ := hσ v
  exact ⟨e.trans (inducedComplIso G ({σ v}ᶜ : Set V))⟩
