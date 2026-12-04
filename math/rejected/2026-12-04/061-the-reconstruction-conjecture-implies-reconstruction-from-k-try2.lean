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
/-- Two graphs on the same finite vertex set with at least `k + 2` vertices, whose
subgraphs obtained by deleting any `k`-set `S` of vertices are pairwise isomorphic,
are isomorphic. -/
def Result : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] (G H : SimpleGraph V),
    k + 2 ≤ Fintype.card V →
    (∀ S : Finset V, S.card = k →
      Nonempty (G.induce ((S : Set V)ᶜ) ≃g H.induce ((S : Set V)ᶜ))) →
    Nonempty (G ≃g H)

-- @@ Proof
def induceAll {V : Type} (G : SimpleGraph V) (s : Set V) (hs : ∀ x, x ∈ s) :
    G.induce s ≃g G :=
  ⟨⟨Subtype.val, fun x => ⟨x, hs x⟩, fun _ => rfl, fun _ => rfl⟩,
    by intro a b; first | exact Iff.rfl | simp⟩

theorem nested {V : Type} (G : SimpleGraph V) (a : Set V) (b : Set a) (c : Set V)
    (h : ∀ x : V, x ∈ c ↔ ∃ hx : x ∈ a, (⟨x, hx⟩ : a) ∈ b) :
    Nonempty ((G.induce a).induce b ≃g G.induce c) := by
  refine ⟨⟨⟨fun y => ⟨y.1.1, (h _).2 ⟨y.1.2, y.2⟩⟩,
    fun z => ⟨⟨z.1, ((h _).1 z.2).1⟩, ((h _).1 z.2).2⟩,
    fun y => rfl, fun z => rfl⟩, ?_⟩⟩
  intro p q
  first | exact Iff.rfl | simp

theorem card_compl_single {V : Type} [Fintype V] (v : V) [Fintype ({v}ᶜ : Set V)] :
    Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  first
  | (have h1 : Fintype.card ({v}ᶜ : Set V) = Fintype.card {b : V // b ≠ v} :=
        Fintype.card_congr (Equiv.subtypeEquivRight (fun x => Set.mem_compl_singleton_iff))
     have h2 : Fintype.card (Option {b : V // b ≠ v}) = Fintype.card V :=
        Fintype.card_congr (Equiv.optionSubtypeNe v)
     rw [Fintype.card_option] at h2
     omega)
  | (rw [Fintype.card_compl_set, Set.card_singleton]
     have := Fintype.card_pos_iff.2 ⟨v⟩
     omega)

theorem cons_facts {V : Type} (v : V) (S' : Finset ({v}ᶜ : Set V)) :
    ∃ S : Finset V, S.card = S'.card + 1 ∧
      ∀ x : V, x ∈ ((S : Set V))ᶜ ↔
        ∃ hx : x ∈ ({v}ᶜ : Set V), (⟨x, hx⟩ : ({v}ᶜ : Set V)) ∈
          ((S' : Set ({v}ᶜ : Set V)))ᶜ := by
  refine ⟨Finset.cons v (S'.map (Function.Embedding.subtype _)) ?_, ?_, ?_⟩
  · rw [Finset.mem_map]
    rintro ⟨a, _, ha⟩
    exact (Set.mem_compl_iff _ _).1 a.2 (Set.mem_singleton_iff.2 ha)
  · rw [Finset.card_cons, Finset.card_map]
  · intro x
    constructor
    · intro hx
      rw [Set.mem_compl_iff, Finset.mem_coe] at hx
      have hxv : x ∈ ({v}ᶜ : Set V) := by
        rw [Set.mem_compl_iff]
        intro h'
        exact hx (Finset.mem_cons.2 (Or.inl (Set.mem_singleton_iff.1 h')))
      refine ⟨hxv, ?_⟩
      rw [Set.mem_compl_iff, Finset.mem_coe]
      intro hm
      exact hx (Finset.mem_cons.2 (Or.inr (Finset.mem_map.2 ⟨_, hm, rfl⟩)))
    · rintro ⟨hxv, hnot⟩
      rw [Set.mem_compl_iff, Finset.mem_coe] at hnot ⊢
      intro hm
      rcases Finset.mem_cons.1 hm with h1 | h1
      · exact (Set.mem_compl_iff _ _).1 hxv (Set.mem_singleton_iff.2 h1)
      · obtain ⟨a, ha, hax⟩ := Finset.mem_map.1 h1
        apply hnot
        have : a = ⟨x, hxv⟩ := Subtype.ext hax
        rw [← this]
        exact ha

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Hypothesis at hyp
  unfold Result
  intro k
  induction k with
  | zero =>
    intro V _ G H _ h
    obtain ⟨e⟩ := h ∅ Finset.card_empty
    have hs : ∀ x : V, x ∈ ((↑(∅ : Finset V) : Set V))ᶜ := fun x => by simp
    exact ⟨(induceAll G _ hs).symm.trans (e.trans (induceAll H _ hs))⟩
  | succ k ih =>
    intro V _ G H hcard h
    apply hyp V V G H (by omega)
    refine ⟨Equiv.refl V, fun v => ?_⟩
    haveI hfin : Fintype ({v}ᶜ : Set V) := Fintype.ofFinite _
    have hc := card_compl_single v
    have key : ∀ S' : Finset ({v}ᶜ : Set V), S'.card = k →
        Nonempty ((G.induce ({v}ᶜ : Set V)).induce ((S' : Set ({v}ᶜ : Set V))ᶜ) ≃g
          (H.induce ({v}ᶜ : Set V)).induce ((S' : Set ({v}ᶜ : Set V))ᶜ)) := by
      intro S' hS'
      obtain ⟨S, hScard, hSmem⟩ := cons_facts v S'
      obtain ⟨e⟩ := h S (by omega)
      obtain ⟨e1⟩ := nested G ({v}ᶜ : Set V) ((S' : Set ({v}ᶜ : Set V))ᶜ)
        ((S : Set V)ᶜ) hSmem
      obtain ⟨e2⟩ := nested H ({v}ᶜ : Set V) ((S' : Set ({v}ᶜ : Set V))ᶜ)
        ((S : Set V)ᶜ) hSmem
      exact ⟨e1.trans (e.trans e2.symm)⟩
    exact @ih ({v}ᶜ : Set V) hfin (G.induce ({v}ᶜ : Set V)) (H.induce ({v}ᶜ : Set V))
      (by omega) key

theorem reverse : Result → Hypothesis := by
  intro hR
  unfold Result at hR
  unfold Hypothesis
  intro V W _ _ G H hcard hhyp
  obtain ⟨σ, hσ⟩ := hhyp
  have key : ∀ v : V, Nonempty ((H.comap σ).induce ({v}ᶜ : Set V) ≃g
      H.induce ({σ v}ᶜ : Set W)) := by
    intro v
    refine ⟨⟨σ.subtypeEquiv (fun a => ?_), ?_⟩⟩
    · simp
    · intro p q
      first | exact Iff.rfl | simp
  obtain ⟨e⟩ := hR 1 V G (H.comap σ) (by omega) (by
    intro S hS
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
    rw [Finset.coe_singleton]
    obtain ⟨e1⟩ := hσ a
    obtain ⟨e2⟩ := key a
    exact ⟨e1.trans e2.symm⟩)
  exact ⟨e.trans (⟨σ, by intro a b; first | exact Iff.rfl | simp⟩ : H.comap σ ≃g H)⟩
