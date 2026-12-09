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
/-- Iterated hypomorphism of depth `k`. Depth `0` is isomorphism; depth `k+1` asks for a
bijection `σ` such that every card `G - v` is iterated-hypomorphic of depth `k` to the card
`H - σ v`. -/
def IterHyp : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHyp k _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A graph with at least `k + 2` vertices is determined up to isomorphism by its iterated
deck of depth `k`. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → IterHyp k V W G H → Nonempty (G ≃g H)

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
    | (simp only [IterHyp] at h; exact h)
  | succ k ih =>
    intro V W _ _ G H hcard h
    have h' : ∃ σ : V ≃ W, ∀ v : V,
        IterHyp k _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) := by
      first
      | exact h
      | (simp only [IterHyp] at h; exact h)
    obtain ⟨σ, hσ⟩ := h'
    have hH : Hypomorphic G H := by
      unfold Hypomorphic
      refine ⟨σ, fun v => ?_⟩
      classical
      haveI : Fintype ↥({v}ᶜ : Set V) := Fintype.ofFinite _
      haveI : Fintype ↥({σ v}ᶜ : Set W) := Fintype.ofFinite _
      have hc : Fintype.card ↥({v}ᶜ : Set V) + 1 = Fintype.card V := by
        first
        | (rw [Fintype.card_compl_set, Fintype.card_unique]
           have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
           omega)
        | (have e : Option ↥({v}ᶜ : Set V) ≃ V := Equiv.optionSubtypeNe v
           rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, ← Nat.card_congr e,
             Nat.card_option])
        | (simp [Fintype.card_compl_set]
           have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
           omega)
      exact ih _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) (by omega) (hσ v)
    exact hyp V W G H (by omega) hH

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Result at hR
  unfold Hypothesis
  intro V W _ _ G H hcard hH
  unfold Hypomorphic at hH
  obtain ⟨σ, hσ⟩ := hH
  refine hR 1 V W G H (by omega) ?_
  first
  | exact ⟨σ, hσ⟩
  | (show ∃ τ : V ≃ W, ∀ v : V,
        IterHyp 0 _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({τ v}ᶜ : Set W))
     exact ⟨σ, hσ⟩)
  | (simp only [IterHyp]; exact ⟨σ, hσ⟩)
