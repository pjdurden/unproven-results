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
/-- Iterated deck tree of depth `n`: depth `0` is isomorphism; depth `n+1` is a bijection
of vertices matching each card `G - v` with `H - σ v` by a depth-`n` deck tree. -/
def DeckTree : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | n + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      DeckTree n ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- Every finite graph on at least `n + 2` vertices is determined up to isomorphism
by its depth-`n` iterated deck tree. -/
def Result : Prop :=
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    n + 2 ≤ Fintype.card V → DeckTree n V W G H → Nonempty (G ≃g H)

-- @@ Proof
theorem card_compl_singleton_aux {V : Type} [Fintype V] (v : V)
    [Fintype ↥({v}ᶜ : Set V)] :
    Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
  first
  | (rw [Fintype.card_compl_set]; simp)
  | (classical
     rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Set.Nat.card_coe_set_eq,
       Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card])
  | (classical
     simp [Fintype.card_subtype_compl])

theorem main : Hypothesis → Result := by
  intro hyp n
  induction n with
  | zero =>
    intro V W _ _ G H _ h
    exact h
  | succ n ih =>
    intro V W _ _ G H hcard h
    obtain ⟨σ, hσ⟩ : ∃ σ : V ≃ W, ∀ v : V,
        DeckTree n ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
          (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) := h
    apply hyp V W G H (by omega)
    refine (⟨σ, fun v => ?_⟩ : ∃ σ : V ≃ W, ∀ v : V,
      Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set W)))
    haveI : Fintype ↥({v}ᶜ : Set V) := Fintype.ofFinite _
    haveI : Fintype ↥({σ v}ᶜ : Set W) := Fintype.ofFinite _
    have hc : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 :=
      card_compl_singleton_aux v
    exact ih ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
      (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) (by omega) (hσ v)
