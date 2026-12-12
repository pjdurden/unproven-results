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
/-- The line graph on a set of unordered pairs: two distinct pairs are adjacent
when they share an endpoint. -/
def lineOn {V : Type} (S : Set (Sym2 V)) : SimpleGraph S where
  Adj e f := e ≠ f ∧ ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)
  symm := by
    constructor
    intro e f h
    obtain ⟨h, v, h1, h2⟩ := h
    exact ⟨fun hh => h hh.symm, v, h2, h1⟩
  loopless := by
    constructor
    intro e h
    exact h.1 rfl

/-- The line graph of `G`: vertices are the edges of `G`. -/
def lineGraphOf {V : Type} (G : SimpleGraph V) : SimpleGraph G.edgeSet :=
  lineOn G.edgeSet

/-- Two graphs are edge-hypomorphic when some bijection of edge sets matches
every edge-deleted subgraph of `G` with an isomorphic edge-deleted subgraph of `H`. -/
def EdgeHypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ τ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
    Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((τ e : H.edgeSet) : Sym2 W)})

def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Nat.card G.edgeSet →
    EdgeHypomorphic G H →
    Nonempty (lineGraphOf G ≃g lineGraphOf H)

-- @@ Proof
lemma lineOn_adj {V : Type} (S : Set (Sym2 V)) (e f : S) :
    (lineOn S).Adj e f ↔ e ≠ f ∧ ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) := Iff.rfl

lemma map_mem_iff {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (e : Sym2 V) : Sym2.map φ e ∈ H.edgeSet ↔ e ∈ G.edgeSet := by
  refine Sym2.ind (fun x y => ?_) e
  change H.Adj (φ x) (φ y) ↔ G.Adj x y
  exact φ.map_adj_iff

lemma map_symm_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (e : Sym2 V) : Sym2.map φ.symm (Sym2.map φ e) = e := by
  refine Sym2.ind (fun x y => ?_) e
  change s(φ.symm (φ x), φ.symm (φ y)) = s(x, y)
  simp

lemma map_map_symm {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (e : Sym2 W) : Sym2.map φ (Sym2.map φ.symm e) = e := by
  refine Sym2.ind (fun x y => ?_) e
  change s(φ (φ.symm x), φ (φ.symm y)) = s(x, y)
  simp

def edgeEquiv {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.edgeSet ≃ H.edgeSet where
  toFun e := ⟨Sym2.map φ e.1, (map_mem_iff φ e.1).2 e.2⟩
  invFun f := ⟨Sym2.map φ.symm f.1, (map_mem_iff φ.symm f.1).2 f.2⟩
  left_inv e := Subtype.ext (map_symm_map φ e.1)
  right_inv f := Subtype.ext (map_map_symm φ f.1)

def lineIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    lineGraphOf G ≃g lineGraphOf H :=
  { toEquiv := edgeEquiv φ
    map_rel_iff' := by
      intro e f
      show (lineOn H.edgeSet).Adj _ _ ↔ (lineOn G.edgeSet).Adj e f
      rw [lineOn_adj, lineOn_adj, (edgeEquiv φ).injective.ne_iff]
      apply and_congr_right
      intro _
      have hm : ∀ x : G.edgeSet,
          ((edgeEquiv φ x : H.edgeSet) : Sym2 W) = Sym2.map φ x.1 := fun x => rfl
      rw [hm, hm]
      constructor
      · rintro ⟨w, hw1, hw2⟩
        rw [Sym2.mem_map] at hw1 hw2
        obtain ⟨a, ha, rfl⟩ := hw1
        obtain ⟨b, hb, hab⟩ := hw2
        have hba : b = a := φ.injective hab
        exact ⟨a, ha, hba ▸ hb⟩
      · rintro ⟨v, hv1, hv2⟩
        exact ⟨φ v, Sym2.mem_map.2 ⟨v, hv1, rfl⟩, Sym2.mem_map.2 ⟨v, hv2, rfl⟩⟩ }

lemma mem_del {V : Type} (G : SimpleGraph V) (e : G.edgeSet) (x : Sym2 V) :
    x ∈ (G.deleteEdges {(e : Sym2 V)}).edgeSet ↔ x ∈ G.edgeSet ∧ x ≠ e.1 := by
  simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, ne_eq]

def deleteIso {V : Type} (G : SimpleGraph V) (e : G.edgeSet) :
    (lineGraphOf G).induce ({e}ᶜ : Set G.edgeSet) ≃g
      lineGraphOf (G.deleteEdges {(e : Sym2 V)}) where
  toFun f := ⟨f.1.1, (mem_del G e _).2
    ⟨f.1.2, fun h => (Set.mem_compl_singleton_iff.1 f.2) (Subtype.ext h)⟩⟩
  invFun g := ⟨⟨g.1, ((mem_del G e _).1 g.2).1⟩,
    Set.mem_compl_singleton_iff.2
      (fun h => ((mem_del G e _).1 g.2).2 (congrArg Subtype.val h))⟩
  left_inv f := rfl
  right_inv g := rfl
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨hne, v, h1, h2⟩
      refine ⟨?_, v, h1, h2⟩
      intro h
      apply hne
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      exact h'
    · rintro ⟨hne, v, h1, h2⟩
      refine ⟨?_, v, h1, h2⟩
      intro h
      apply hne
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      exact h'

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  rintro V W _ _ G H hcard ⟨τ, hτ⟩
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  letI : Fintype H.edgeSet := Fintype.ofFinite _
  have h1 : 3 ≤ Fintype.card G.edgeSet := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  have h2 : Hypomorphic (lineGraphOf G) (lineGraphOf H) := by
    refine ⟨τ, fun e => ?_⟩
    obtain ⟨φ⟩ := hτ e
    exact ⟨((deleteIso G e).trans (lineIso φ)).trans (deleteIso H (τ e)).symm⟩
  exact hyp _ _ _ _ h1 h2
