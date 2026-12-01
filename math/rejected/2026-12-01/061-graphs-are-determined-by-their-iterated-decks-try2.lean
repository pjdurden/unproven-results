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
/-- Iterated hypomorphism: depth `0` is isomorphism; depth `k+1` asks for a bijection `σ`
such that every card `G - v` is depth-`k` hypomorphic to the card `H - σ v`. -/
def IterHypomorphic : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHypomorphic k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite graph on at least `k + 2` vertices is determined up to isomorphism by its
depth-`k` iterated deck structure. -/
def Result : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → IterHypomorphic k V W G H → Nonempty (G ≃g H)

-- @@ Proof
theorem card_compl_single {V : Type} [Fintype V] (v : V) [Fintype ↥({v}ᶜ : Set V)] :
    Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  first
  | (rw [Fintype.card_compl_set]; simp)
  | (rw [Fintype.card_compl_set, Set.card_singleton])
  | simp [Set.toFinset_card, Finset.card_compl]
  | (have h := Fintype.card_subtype_compl (fun x : V => x = v); simp_all)

theorem iter_aux (hyp : Hypothesis) :
    ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
      k + 2 ≤ Fintype.card V → IterHypomorphic k V W G H → Nonempty (G ≃g H) := by
  intro k
  induction k with
  | zero =>
    intro V W _ _ G H _ h
    exact h
  | succ k ih =>
    intro V W _ _ G H hcard h
    classical
    have h' : ∃ σ : V ≃ W, ∀ v : V,
        IterHypomorphic k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
          (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) := h
    obtain ⟨σ, hσ⟩ := h'
    apply hyp V W G H (by omega)
    refine ⟨σ, fun v => ?_⟩
    have hc : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := card_compl_single v
    exact ih ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
      (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) (by omega) (hσ v)

theorem main : Hypothesis → Result := fun hyp => iter_aux hyp

theorem reverse : Result → Hypothesis := by
  intro hR V W _ _ G H h3 hh
  exact hR 1 V W G H (by omega) (hh : IterHypomorphic 1 V W G H)
