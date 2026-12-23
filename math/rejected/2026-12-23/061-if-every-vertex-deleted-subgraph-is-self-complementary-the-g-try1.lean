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
/-- If every one-vertex-deleted subgraph of a finite graph on at least 3 vertices is
self-complementary, then the graph itself is self-complementary. -/
def Result : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
    (∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g (G.induce ({v}ᶜ : Set V))ᶜ)) →
    Nonempty (G ≃g Gᶜ)

-- @@ Proof
/-- Complementing commutes with taking an induced subgraph. -/
def induceComplIso {V : Type} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ ≃g Gᶜ.induce s :=
  { toEquiv := Equiv.refl _
    map_rel_iff' := by
      intro a b
      change (Gᶜ.Adj a.1 b.1) ↔ (a ≠ b ∧ ¬ G.Adj a.1 b.1)
      rw [SimpleGraph.compl_adj]
      exact and_congr_left' (not_congr Subtype.ext_iff.symm) }

theorem main : Hypothesis → Result := by
  intro h V _ G hcard hcards
  apply h V V G Gᶜ hcard
  refine ⟨Equiv.refl V, fun v => ?_⟩
  obtain ⟨e⟩ := hcards v
  exact ⟨e.trans (induceComplIso G _)⟩
