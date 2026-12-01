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
/-- A finite graph on at least 3 vertices whose deck is closed under complementation
(each card `G - v` is isomorphic to the complement of the card `G - σ v`, for a
bijection `σ`) is self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
    (∃ σ : V ≃ V, ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({σ v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)

-- @@ Proof
lemma induce_compl_eq {V : Type} (G : SimpleGraph V) (s : Set V) :
    (Gᶜ).induce s = (G.induce s)ᶜ := by
  ext u v
  show (u.1 ≠ v.1 ∧ ¬ G.Adj u.1 v.1) ↔ (u ≠ v ∧ ¬ G.Adj u.1 v.1)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (congrArg Subtype.val h), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (Subtype.ext h), h2⟩

theorem main : Hypothesis → Result := by
  intro hyp V _ G hcard hσ
  obtain ⟨σ, hσ⟩ := hσ
  apply hyp V V G Gᶜ hcard
  refine ⟨σ, fun v => ?_⟩
  rw [induce_compl_eq]
  exact hσ v
