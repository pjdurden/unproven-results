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
/-- `G` and `H` are deck-hypomorphic: some vertex bijection `σ` makes each card `G - v`
hypomorphic (same deck) to the card `H - σ v`, without requiring the cards to be isomorphic. -/
def DeckHypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ σ : V ≃ W, ∀ v : V,
    Hypomorphic (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite simple graph on at least 4 vertices is determined up to isomorphism by the
decks of its cards. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    4 ≤ Fintype.card V → DeckHypomorphic G H → Nonempty (G ≃g H)

-- @@ Proof
theorem card_compl_singleton_ge {V : Type} [Fintype V] (v : V)
    [Fintype ↥({v}ᶜ : Set V)] :
    Fintype.card V ≤ Fintype.card ↥({v}ᶜ : Set V) + 1 := by
  classical
  let f : V → Option ↥({v}ᶜ : Set V) := fun x =>
    if h : x = v then none else some ⟨x, by simpa using h⟩
  have hf : Function.Injective f := by
    intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · rw [ha, hb]
    · subst ha
      simp [f, hb] at hab
    · subst hb
      simp [f, ha] at hab
    · simpa [f, ha, hb] using hab
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_option] using this

theorem main : Hypothesis → Result := by
  rintro hyp V W _ _ G H h4 ⟨σ, hσ⟩
  classical
  exact hyp V W G H (by omega) ⟨σ, fun v => by
    have hc := card_compl_singleton_ge v
    exact hyp _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))
      (by omega) (hσ v)⟩
