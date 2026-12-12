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
/-- A graph is vertex-transitive when its automorphism group acts transitively on vertices. -/
def IsVertexTransitive {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v w : V, ∃ φ : G ≃g G, φ v = w

def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Fintype.card V →
    Hypomorphic G H →
    (IsVertexTransitive G ↔ IsVertexTransitive H)

-- @@ Proof
theorem vt_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsVertexTransitive G) : IsVertexTransitive H := by
  intro v w
  obtain ⟨φ, hφ⟩ := hG (RelIso.symm e v) (RelIso.symm e w)
  refine ⟨RelIso.trans (RelIso.trans (RelIso.symm e) φ) e, ?_⟩
  rw [RelIso.trans_apply, RelIso.trans_apply, hφ, RelIso.apply_symm_apply]

theorem main : Hypothesis → Result := by
  intro hyp V W _ _ G H hV hGH
  obtain ⟨e⟩ := hyp V W G H hV hGH
  exact ⟨fun h => vt_of_iso e h, fun h => vt_of_iso (RelIso.symm e) h⟩
