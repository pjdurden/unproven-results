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
/-- If the deck of `G` is closed under complementation (some bijection `σ` matches each card
`G - v` with the complement of the card `G - σ v`), then `G` is self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({σ v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)

-- @@ Proof
/-- Complement commutes with taking induced subgraphs. -/
def complInduceIso {V : Type} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ ≃g (Gᶜ).induce s where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro a b
    change (a.1 ≠ b.1 ∧ ¬ G.Adj a.1 b.1) ↔ (a ≠ b ∧ ¬ G.Adj a.1 b.1)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (congrArg Subtype.val h), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (Subtype.ext h), h2⟩

theorem main : Hypothesis → Result := by
  rintro hyp V _ G hcard ⟨σ, hσ⟩
  refine hyp V V G Gᶜ hcard ?_
  unfold Hypomorphic
  refine ⟨σ, fun v => ?_⟩
  obtain ⟨e⟩ := hσ v
  exact ⟨e.trans (complInduceIso G _)⟩
