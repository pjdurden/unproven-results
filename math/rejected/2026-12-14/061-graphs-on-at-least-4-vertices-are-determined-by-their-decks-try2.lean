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
/-- A graph on at least 4 vertices is determined by its "deck of decks": if a bijection
`σ` matches each card `G - v` with a card `H - σ v` having the same deck (the two cards
are hypomorphic, using bijections that may vary from card to card), then `G ≅ H`. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    4 ≤ Fintype.card V →
    (∃ σ : V ≃ W, ∀ v : V,
      Hypomorphic (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))) →
    Nonempty (G ≃g H)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hyp V W _ _ G H hcard hdd
  classical
  obtain ⟨σ, hσ⟩ := hdd
  refine hyp V W G H (by omega) ⟨σ, fun v => ?_⟩
  refine hyp _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) ?_ (hσ v)
  have h2 : Fintype.card V ≤ Fintype.card (Option ↥({v}ᶜ : Set V)) :=
    Fintype.card_le_of_injective
      (fun w => if h : w = v then none else some ⟨w, by simpa using h⟩)
      (by
        intro a b hab
        by_cases ha : a = v <;> by_cases hb : b = v <;> simp_all)
  rw [Fintype.card_option] at h2
  first
  | omega
  | (simp only [Fintype.card_eq_nat_card] at h2 hcard ⊢; omega)
