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
/-- Hypomorphic finite graphs with at least 3 vertices have equally many automorphisms. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Fintype.card V →
    Hypomorphic G H →
    Nat.card (G ≃g G) = Nat.card (H ≃g H)

-- @@ Proof
/-- Conjugation by a graph isomorphism identifies the automorphism sets. -/
def conjEquiv {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (G ≃g G) ≃ (H ≃g H) where
  toFun f := (e.symm.trans f).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv f := RelIso.ext (fun x => by simp)
  right_inv g := RelIso.ext (fun x => by simp)

theorem main : Hypothesis → Result := by
  intro hyp V W _ _ G H h3 hH
  obtain ⟨e⟩ := hyp V W G H h3 hH
  exact Nat.card_congr (conjEquiv e)
