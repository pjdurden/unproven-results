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
/-- `NestedHyp k V W G H`: `G` and `H` are `k`-fold hypomorphic.
Level 0 means isomorphic. Level `k+1` means some bijection `σ` makes every card `G - v`
`k`-fold hypomorphic to the card `H - σ v`. -/
def NestedHyp : (k : ℕ) → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      NestedHyp k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite graph with at least `k + 2` vertices is determined up to isomorphism by any
`k`-level nested deletion tree. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → NestedHyp k V W G H → Nonempty (G ≃g H)

-- @@ Proof
theorem nested_aux (hyp : Hypothesis) : ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → NestedHyp k V W G H → Nonempty (G ≃g H) := by
  intro k
  induction k with
  | zero =>
    intro V W _ _ G H _ h
    first
    | exact h
    | (simp only [NestedHyp] at h; exact h)
  | succ k ih =>
    intro V W _ _ G H hcard h
    classical
    try simp only [NestedHyp] at h
    obtain ⟨σ, hσ⟩ := h
    have key : Hypomorphic G H := by
      refine ⟨σ, fun v => ?_⟩
      have hc : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
        first
        | (rw [Fintype.card_compl_set]; simp)
        | simp [Fintype.card_compl_set]
        | (rw [← Set.toFinset_card]; simp [Set.toFinset_compl, Finset.card_compl])
        | simp
      exact ih ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) (by omega) (hσ v)
    exact hyp V W G H (by omega) key

theorem main : Hypothesis → Result := by
  intro hyp k V W _ _ G H hcard h
  exact nested_aux hyp k V W G H hcard h

theorem reverse : Result → Hypothesis := by
  intro hR V W _ _ G H hc hG
  obtain ⟨σ, hσ⟩ := hG
  exact hR 1 V W G H (by omega) ⟨σ, fun v => hσ v⟩
