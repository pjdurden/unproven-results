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
/-- `IterHypo k G H`: `G` and `H` are `k`-fold hypomorphic. At level 0 this means
isomorphic; at level `k+1` some bijection `σ` makes every `G - v` `k`-fold hypomorphic
to `H - σ v`. -/
def IterHypo : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHypo k (↥({v}ᶜ : Set V)) (↥({σ v}ᶜ : Set W))
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite graph on at least `k + 2` vertices is determined up to isomorphism by any
`k`-fold iterated deck structure. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → IterHypo k V W G H → Nonempty (G ≃g H)

-- @@ Proof
theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro k
  induction k with
  | zero =>
    intro V W _ _ G H _ h
    first
      | exact h
      | (simp only [IterHypo] at h; exact h)
  | succ k ih =>
    intro V W _ _ G H hk h
    classical
    try simp only [IterHypo] at h
    obtain ⟨σ, hσ⟩ := h
    refine hyp V W G H (by omega) ⟨σ, fun v => ?_⟩
    have h1 := Fintype.card_compl_set ({v} : Set V)
    have h2 : Fintype.card ↥({v} : Set V) = 1 := by
      first
        | simp
        | exact Set.card_singleton v
        | exact Fintype.card_unique
    have hcard : k + 2 ≤ Fintype.card ↥({v}ᶜ : Set V) := by omega
    exact ih _ _ _ _ hcard (hσ v)
