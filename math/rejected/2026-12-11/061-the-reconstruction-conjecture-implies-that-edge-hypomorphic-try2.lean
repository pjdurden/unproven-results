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
/-- The line graph of `G`: its vertices are the edges of `G`, and two distinct edges are
adjacent when they share an endpoint. -/
def lineG {V : Type} (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e f := (e : Sym2 V) ≠ (f : Sym2 V) ∧ ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)
  symm := by
    constructor
    intro a b h
    obtain ⟨hne, v, h1, h2⟩ := h
    exact ⟨fun h' => hne h'.symm, v, h2, h1⟩
  loopless := by
    constructor
    intro a h
    exact h.1 rfl

/-- `G` and `H` are edge-hypomorphic: some bijection `τ` between their edge sets makes each
edge-deleted subgraph `G - e` isomorphic to `H - τ e` (same edge-deck). -/
def EdgeHypomorphic {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ τ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
    Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((τ e) : Sym2 W)})

/-- Edge-hypomorphic finite graphs with at least 3 edges have isomorphic line graphs. -/
def Result : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ Nat.card G.edgeSet → EdgeHypomorphic G H → Nonempty (lineG G ≃g lineG H)

-- @@ Proof
lemma mem_map_common {V W : Type} {f : V → W} (hf : Function.Injective f) (e e' : Sym2 V) :
    (∃ w, w ∈ Sym2.map f e ∧ w ∈ Sym2.map f e') ↔ ∃ v, v ∈ e ∧ v ∈ e' := by
  constructor
  · rintro ⟨w, h1, h2⟩
    rw [Sym2.mem_map] at h1 h2
    obtain ⟨a, ha, rfl⟩ := h1
    obtain ⟨b, hb, hab⟩ := h2
    rw [hf hab] at hb
    exact ⟨a, ha, hb⟩
  · rintro ⟨v, h1, h2⟩
    exact ⟨f v, Sym2.mem_map.2 ⟨v, h1, rfl⟩, Sym2.mem_map.2 ⟨v, h2, rfl⟩⟩

lemma map_mem_edgeSet {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (e : Sym2 V) : Sym2.map φ e ∈ H.edgeSet ↔ e ∈ G.edgeSet := by
  refine Sym2.ind (fun a b => ?_) e
  show s(φ a, φ b) ∈ H.edgeSet ↔ s(a, b) ∈ G.edgeSet
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
  exact RelIso.map_rel_iff φ

lemma map_symm_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (x : Sym2 V) : Sym2.map φ.symm (Sym2.map φ x) = x := by
  refine Sym2.ind (fun a b => ?_) x
  show s(φ.symm (φ a), φ.symm (φ b)) = s(a, b)
  rw [RelIso.symm_apply_apply, RelIso.symm_apply_apply]

lemma map_map_symm {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (x : Sym2 W) : Sym2.map φ (Sym2.map φ.symm x) = x := by
  refine Sym2.ind (fun a b => ?_) x
  show s(φ (φ.symm a), φ (φ.symm b)) = s(a, b)
  rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply]

/-- A graph isomorphism induces an isomorphism of line graphs. -/
def lineIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    lineG G ≃g lineG H where
  toFun e := ⟨Sym2.map φ e.1, (map_mem_edgeSet φ e.1).2 e.2⟩
  invFun e := ⟨Sym2.map φ.symm e.1, (map_mem_edgeSet φ.symm e.1).2 e.2⟩
  left_inv e := Subtype.ext (map_symm_map φ e.1)
  right_inv e := Subtype.ext (map_map_symm φ e.1)
  map_rel_iff' := by
    intro e f
    show (Sym2.map φ e.1 ≠ Sym2.map φ f.1 ∧
        ∃ w, w ∈ Sym2.map φ e.1 ∧ w ∈ Sym2.map φ f.1) ↔
      (e.1 ≠ f.1 ∧ ∃ v, v ∈ e.1 ∧ v ∈ f.1)
    constructor
    · rintro ⟨hne, hc⟩
      exact ⟨fun h => hne (congrArg (Sym2.map φ) h),
        (mem_map_common (RelIso.injective φ) _ _).1 hc⟩
    · rintro ⟨hne, hc⟩
      exact ⟨fun h => hne (Sym2.map.injective (RelIso.injective φ) h),
        (mem_map_common (RelIso.injective φ) _ _).2 hc⟩

lemma mem_del {V : Type} (G : SimpleGraph V) (e x : Sym2 V) :
    x ∈ (G.deleteEdges {e}).edgeSet ↔ x ∈ G.edgeSet ∧ x ≠ e := by
  simp [SimpleGraph.edgeSet_deleteEdges]

/-- Deleting the edge `e` from `G` corresponds to deleting the vertex `e` from the line graph. -/
def lineDelIso {V : Type} (G : SimpleGraph V) (e : G.edgeSet) :
    lineG (G.deleteEdges {(e : Sym2 V)}) ≃g (lineG G).induce ({e}ᶜ : Set G.edgeSet) where
  toFun x := ⟨⟨x.1, ((mem_del G e.1 x.1).1 x.2).1⟩,
    Set.mem_compl_singleton_iff.2
      (fun h => ((mem_del G e.1 x.1).1 x.2).2 (congrArg Subtype.val h))⟩
  invFun y := ⟨y.1.1, (mem_del G e.1 y.1.1).2 ⟨y.1.2,
    fun h => (Set.mem_compl_singleton_iff.1 y.2) (Subtype.ext h)⟩⟩
  left_inv x := rfl
  right_inv y := rfl
  map_rel_iff' := by
    intro a b
    exact Iff.rfl

theorem main : Hypothesis → Result := by
  intro hyp V W _ _ G H h3 hE
  classical
  obtain ⟨τ, hτ⟩ := hE
  have hcard : 3 ≤ Fintype.card G.edgeSet := by
    rw [← Nat.card_eq_fintype_card]
    exact h3
  apply hyp G.edgeSet H.edgeSet (lineG G) (lineG H) hcard
  unfold Hypomorphic
  refine ⟨τ, fun e => ?_⟩
  obtain ⟨φ⟩ := hτ e
  exact ⟨RelIso.trans (RelIso.trans (RelIso.symm (lineDelIso G e)) (lineIso φ))
    (lineDelIso H (τ e))⟩
