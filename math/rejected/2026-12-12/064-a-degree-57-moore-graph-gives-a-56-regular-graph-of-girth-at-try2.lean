-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A graph with no triangles in which two distinct vertices never have two different
common neighbours; equivalently, a graph containing no 3-cycle and no 4-cycle
(girth at least 5). -/
def NoC3C4 {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
  (∀ u v w₁ w₂ : V, u ≠ v → G.Adj u w₁ → G.Adj w₁ v → G.Adj u w₂ → G.Adj w₂ v → w₁ = w₂)

/-- There is a 56-regular graph on 3192 vertices with no 3-cycle and no 4-cycle. -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    Fintype.card V = 3192 ∧ H.IsRegularOfDegree 56 ∧ NoC3C4 H

-- @@ Proof
open SimpleGraph

lemma girth5_no_triangle {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : c ≠ a := G.ne_of_adj hca
  have hw : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil)) : G.Walk a a).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.cons_isPath_iff, Walk.IsPath.nil, h1, h2, h3, h1.symm, h2.symm, h3.symm]
    · simp [Walk.edges_cons, Walk.edges_nil, Sym2.eq_iff, h1, h2, h3, h1.symm, h2.symm,
        h3.symm]
  have := hw.girth_le_length
  simp only [Walk.length_cons, Walk.length_nil] at this
  omega

lemma girth5_no_square {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5)
    {u v w₁ w₂ : V} (huv : u ≠ v) (h1 : G.Adj u w₁) (h2 : G.Adj w₁ v) (h3 : G.Adj u w₂)
    (h4 : G.Adj w₂ v) : w₁ = w₂ := by
  by_contra hne
  have a1 : u ≠ w₁ := G.ne_of_adj h1
  have a2 : w₁ ≠ v := G.ne_of_adj h2
  have a3 : u ≠ w₂ := G.ne_of_adj h3
  have a4 : w₂ ≠ v := G.ne_of_adj h4
  have hw : (Walk.cons h1 (Walk.cons h2 (Walk.cons h4.symm (Walk.cons h3.symm Walk.nil))) :
      G.Walk u u).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [Walk.cons_isPath_iff, Walk.IsPath.nil, huv, a1, a2, a3, a4, hne, huv.symm,
        a1.symm, a2.symm, a3.symm, a4.symm, Ne.symm hne]
    · simp [Walk.edges_cons, Walk.edges_nil, Sym2.eq_iff, huv, a1, a2, a3, a4, hne,
        huv.symm, a1.symm, a2.symm, a3.symm, a4.symm, Ne.symm hne]
  have := hw.girth_le_length
  simp only [Walk.length_cons, Walk.length_nil] at this
  omega

lemma noC3C4_of_girth {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) : NoC3C4 G :=
  ⟨fun _ _ _ hab hbc hca => girth5_no_triangle hg hab hbc hca,
   fun _ _ _ _ huv h1 h2 h3 h4 => girth5_no_square hg huv h1 h2 h3 h4⟩

lemma noC3C4_comap {V W : Type*} {G : SimpleGraph W} (hG : NoC3C4 G) (f : V → W)
    (hf : Function.Injective f) : NoC3C4 (G.comap f) :=
  ⟨fun a b c hab hbc hca => hG.1 (f a) (f b) (f c) hab hbc hca,
   fun u v w₁ w₂ huv h1 h2 h3 h4 =>
    hf (hG.2 (f u) (f v) (f w₁) (f w₂) (fun h => huv (hf h)) h1 h2 h3 h4)⟩

lemma diam2_common {V : Type*} [Nonempty V] {G : SimpleGraph V} (hd : G.diam = 2)
    {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) : ∃ w, G.Adj u w ∧ G.Adj w v := by
  have hne : G.ediam ≠ ⊤ := by
    intro h
    have h0 : G.diam = 0 := by simp [SimpleGraph.diam, h]
    omega
  have hconn : G.Connected := by
    by_contra hc
    exact hne (SimpleGraph.ediam_eq_top_of_not_connected hc)
  have hle : G.dist u v ≤ 2 := by
    have := SimpleGraph.dist_le_diam hne (u := u) (v := v)
    omega
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp] at hle
  cases p with
  | nil => exact absurd rfl huv
  | cons h p =>
    cases p with
    | nil => exact absurd h hn
    | cons h' p =>
      cases p with
      | nil => exact ⟨_, h, h'⟩
      | cons h'' p =>
        simp only [Walk.length_cons] at hle
        omega

lemma card_far {G : SimpleGraph (Fin 3250)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (v : Fin 3250) (S : Finset (Fin 3250))
    (hmem : ∀ w, w ∈ S ↔ w ≠ v ∧ ¬ G.Adj v w) : S.card = 3192 := by
  have hv : v ∉ G.neighborFinset v := by simp
  have hT : (insert v (G.neighborFinset v)).card = 58 := by
    rw [Finset.card_insert_of_notMem hv, G.card_neighborFinset_eq_degree, hreg v]
  have hU : S ∪ insert v (G.neighborFinset v) = Finset.univ := by
    ext y
    simp only [Finset.mem_union, hmem, Finset.mem_insert, mem_neighborFinset,
      Finset.mem_univ, iff_true]
    by_cases h1 : y = v
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : G.Adj v y
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  have hI : S ∩ insert v (G.neighborFinset v) = ∅ := by
    ext y
    constructor
    · intro hy
      rw [Finset.mem_inter, hmem, Finset.mem_insert, mem_neighborFinset] at hy
      rcases hy with ⟨⟨h1, h2⟩, h3 | h3⟩
      · exact absurd h3 h1
      · exact absurd h3 h2
    · intro hy
      simp at hy
  have hc := Finset.card_union_add_card_inter S (insert v (G.neighborFinset v))
  rw [hU, hI, hT, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hc
  omega

lemma far_degree {G : SimpleGraph (Fin 3250)} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hg : G.girth = 5) (hd : G.diam = 2)
    (v : Fin 3250) (S : Finset (Fin 3250)) (hmem : ∀ w, w ∈ S ↔ w ≠ v ∧ ¬ G.Adj v w)
    (w : Fin 3250) (hw : w ∈ S) :
    ((G.neighborFinset w).filter (· ∈ S)).card = 56 := by
  obtain ⟨hwv, hwn⟩ := (hmem w).mp hw
  obtain ⟨u, hvu, huw⟩ := diam2_common hd (Ne.symm hwv) hwn
  have hB : (G.neighborFinset w).filter (· ∉ S) = {u} := by
    ext y
    simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton, hmem]
    constructor
    · rintro ⟨hy, hyS⟩
      by_cases hyv : y = v
      · rw [hyv] at hy
        exact absurd hy.symm hwn
      · have hvy : G.Adj v y := by
          by_contra hc
          exact hyS ⟨hyv, hc⟩
        exact girth5_no_square hg (Ne.symm hwv) hvy hy.symm hvu huw
    · rintro rfl
      exact ⟨huw.symm, fun h => h.2 hvu⟩
  have hU : (G.neighborFinset w).filter (· ∈ S) ∪ (G.neighborFinset w).filter (· ∉ S) =
      G.neighborFinset w := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hs : y ∈ S
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr ⟨h, hs⟩
  have hI : (G.neighborFinset w).filter (· ∈ S) ∩ (G.neighborFinset w).filter (· ∉ S) = ∅ := by
    ext y
    constructor
    · intro hy
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hy
      exact absurd hy.1.2 hy.2.2
    · intro hy
      simp at hy
  have hc := Finset.card_union_add_card_inter ((G.neighborFinset w).filter (· ∈ S))
    ((G.neighborFinset w).filter (· ∉ S))
  rw [hU, hI, hB, Finset.card_empty, Finset.card_singleton, G.card_neighborFinset_eq_degree,
    hreg w] at hc
  omega

lemma map_nbrs (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj] (S : Finset (Fin 3250))
    [DecidableRel (G.comap (Subtype.val : S → Fin 3250)).Adj] (x : S) :
    ((G.comap (Subtype.val : S → Fin 3250)).neighborFinset x).map
      (Function.Embedding.subtype (· ∈ S)) = (G.neighborFinset x.1).filter (· ∈ S) := by
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, mem_neighborFinset]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, a.2⟩
  · rintro ⟨hy, hyS⟩
    exact ⟨⟨y, hyS⟩, hy, rfl⟩

lemma card_nbrs_comap (G : SimpleGraph (Fin 3250)) [DecidableRel G.Adj] (S : Finset (Fin 3250))
    [DecidableRel (G.comap (Subtype.val : S → Fin 3250)).Adj] (x : S) :
    ((G.comap (Subtype.val : S → Fin 3250)).neighborFinset x).card =
      ((G.neighborFinset x.1).filter (· ∈ S)).card := by
  rw [← map_nbrs G S x, Finset.card_map]

theorem main : Hypothesis → Result := by
  rintro ⟨G, hdec, hreg, hg, hd⟩
  obtain ⟨v⟩ : Nonempty (Fin 3250) := ⟨0⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3250),
      S = Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) := ⟨_, rfl⟩
  have hmem : ∀ w, w ∈ S ↔ w ≠ v ∧ ¬ G.Adj v w := by
    intro w
    rw [hS]
    simp
  letI dH : DecidableRel (G.comap (Subtype.val : S → Fin 3250)).Adj :=
    fun a b => hdec a.1 b.1
  refine ⟨S, inferInstance, G.comap (Subtype.val : S → Fin 3250), dH, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact card_far hreg v S hmem
  · intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_nbrs_comap G S x]
    exact far_degree hreg hg hd v S hmem x.1 x.2
  · exact noC3C4_comap (noC3C4_of_girth hg) Subtype.val Subtype.val_injective
