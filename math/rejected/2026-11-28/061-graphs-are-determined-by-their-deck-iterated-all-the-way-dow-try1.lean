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
/-- Iterated hypomorphism: level 0 is isomorphism; level k+1 asks for a bijection of
vertices under which corresponding one-vertex-deleted subgraphs are level-k hypomorphic. -/
def IterHypo : ℕ → (V W : Type) → SimpleGraph V → SimpleGraph W → Prop
  | 0, _, _, G, H => Nonempty (G ≃g H)
  | k + 1, V, W, G, H => ∃ σ : V ≃ W, ∀ v : V,
      IterHypo k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))

/-- A finite graph on n ≥ 2 vertices is determined up to isomorphism by its deck
iterated n - 2 times (down to two-vertex cards). -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    2 ≤ Fintype.card V → IterHypo (Fintype.card V - 2) V W G H → Nonempty (G ≃g H)

-- @@ Proof
theorem card_cards {V : Type} [Fintype V] (v : V) [Fintype ↥({v}ᶜ : Set V)] :
    Fintype.card ↥({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  have e1 : ↥({v}ᶜ : Set V) ≃ {b // b ≠ v} :=
    Equiv.subtypeEquivRight (fun x => by simp)
  rw [Fintype.card_congr e1, ← Fintype.card_option]
  first
  | exact Fintype.card_congr (Equiv.optionSubtypeNe v)
  | (rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
     have := Fintype.card_pos_iff.2 ⟨v⟩
     omega)

theorem iter_iso (hH : Hypothesis) : ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    k + 2 ≤ Fintype.card V → IterHypo k V W G H → Nonempty (G ≃g H) := by
  intro k
  induction k with
  | zero =>
    intro V W _ _ G H _ h
    exact h
  | succ k ih =>
    intro V W _ _ G H hc h
    classical
    have h' : ∃ σ : V ≃ W, ∀ v : V,
        IterHypo k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
          (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) := h
    obtain ⟨σ, hσ⟩ := h'
    refine hH V W G H (by omega) ⟨σ, fun v => ?_⟩
    have hv := card_cards v
    exact ih _ _ (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W)) (by omega) (hσ v)

theorem main : Hypothesis → Result := by
  intro hH V W _ _ G H h2 h
  exact iter_iso hH _ V W G H (by omega) h

def cardIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (v : V) :
    G.induce ({v}ᶜ : Set V) ≃g H.induce ({φ v}ᶜ : Set W) where
  toEquiv := φ.toEquiv.subtypeEquiv (fun a => by
    first
    | (simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
       exact not_congr φ.injective.eq_iff.symm)
    | (simp; done))
  map_rel_iff' := by
    intro a b
    first
    | (show H.Adj (φ a.1) (φ b.1) ↔ G.Adj a.1 b.1
       exact φ.map_adj_iff)
    | exact φ.map_adj_iff
    | (simp; done)

theorem isoIter : ∀ (k : ℕ) (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W),
    (G ≃g H) → IterHypo k V W G H := by
  intro k
  induction k with
  | zero =>
    intro V W G H φ
    exact ⟨φ⟩
  | succ k ih =>
    intro V W G H φ
    show ∃ σ : V ≃ W, ∀ v : V,
        IterHypo k ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
          (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))
    exact ⟨φ.toEquiv, fun v => ih _ _ _ _ (cardIso φ v)⟩

theorem reverse : Result → Hypothesis := by
  intro hR V W _ _ G H h3 hyp
  obtain ⟨σ, hσ⟩ := hyp
  apply hR V W G H (by omega)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V - 2 = m + 1 := ⟨Fintype.card V - 3, by omega⟩
  rw [hm]
  show ∃ σ : V ≃ W, ∀ v : V,
      IterHypo m ↥({v}ᶜ : Set V) ↥({σ v}ᶜ : Set W)
        (G.induce ({v}ᶜ : Set V)) (H.induce ({σ v}ᶜ : Set W))
  exact ⟨σ, fun v => isoIter m _ _ _ _ (hσ v).some⟩
