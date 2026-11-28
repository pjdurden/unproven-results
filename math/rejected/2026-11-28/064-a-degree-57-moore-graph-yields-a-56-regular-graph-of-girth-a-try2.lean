-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- There is a 56-regular graph on 3192 vertices with no triangle in which any two
distinct vertices have at most one common neighbour; i.e. a 56-regular graph of
girth at least 5 on 3192 vertices. -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    Fintype.card V = 3192 ∧ H.IsRegularOfDegree 56 ∧
    (∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj a c) ∧
    (∀ a b c d : V, a ≠ b → H.Adj a c → H.Adj b c → H.Adj a d → H.Adj b d → c = d)

-- @@ Proof
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

theorem tri_free_of_girth {G : SimpleGraph V} (hg : G.girth = 5) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  have h1 := hab.ne
  have h2 := hbc.ne
  have h3 := hac.ne
  have hw : (Walk.cons hab (Walk.cons hbc (Walk.cons hac.symm Walk.nil)) :
      G.Walk a a).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · simp [Walk.cons_isPath_iff, h1, h2, h3, h1.symm, h2.symm, h3.symm]
    · simp [Sym2.eq_iff, h1, h2, h3, h1.symm, h2.symm, h3.symm]
  have h5 : G.girth ≤ (Walk.cons hab (Walk.cons hbc (Walk.cons hac.symm Walk.nil)) :
      G.Walk a a).length := by
    first
    | exact SimpleGraph.girth_le_length hw
    | exact hw.girth_le_length
  rw [hg] at h5
  revert h5
  simp

theorem c4_free_of_girth {G : SimpleGraph V} (hg : G.girth = 5) {a b c d : V}
    (hab : a ≠ b) (hac : G.Adj a c) (hbc : G.Adj b c) (had : G.Adj a d)
    (hbd : G.Adj b d) : c = d := by
  by_contra hcd
  have h1 := hac.ne
  have h2 := hbc.ne
  have h3 := had.ne
  have h4 := hbd.ne
  have hw : (Walk.cons hac (Walk.cons hbc.symm (Walk.cons hbd (Walk.cons had.symm Walk.nil))) :
      G.Walk a a).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · simp [Walk.cons_isPath_iff, h1, h2, h3, h4, hab, hcd,
        h1.symm, h2.symm, h3.symm, h4.symm, Ne.symm hab, Ne.symm hcd]
    · simp [Sym2.eq_iff, h1, h2, h3, h4, hab, hcd,
        h1.symm, h2.symm, h3.symm, h4.symm, Ne.symm hab, Ne.symm hcd]
  have h5 : G.girth ≤ (Walk.cons hac (Walk.cons hbc.symm (Walk.cons hbd
      (Walk.cons had.symm Walk.nil))) : G.Walk a a).length := by
    first
    | exact SimpleGraph.girth_le_length hw
    | exact hw.girth_le_length
  rw [hg] at h5
  revert h5
  simp

theorem common_nbr_of_diam {G : SimpleGraph V} [Nonempty V] (hd : G.diam = 2) {a b : V}
    (hab : a ≠ b) (hn : ¬ G.Adj a b) : ∃ c, G.Adj a c ∧ G.Adj c b := by
  have hne : G.ediam ≠ ⊤ := by
    intro h
    have h0 : G.diam = 0 := by simp [SimpleGraph.diam, h]
    omega
  have hr : G.Reachable a b := by
    first
    | exact (SimpleGraph.connected_of_ediam_ne_top hne).preconnected a b
    | exact SimpleGraph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top hne (SimpleGraph.edist_le_ediam))
  have hdl : G.dist a b ≤ 2 := by
    have := SimpleGraph.dist_le_diam (G := G) (u := a) (v := b) hne
    omega
  obtain ⟨p, hp⟩ : ∃ p : G.Walk a b, p.length = G.dist a b := by
    first
    | exact hr.exists_walk_length_eq_dist
    | exact SimpleGraph.Reachable.exists_walk_length_eq_dist hr
    | exact hr.exists_walk_of_dist
  have hle : p.length ≤ 2 := by omega
  clear hp hdl
  cases p with
  | nil => exact absurd rfl hab
  | cons h1 q =>
    cases q with
    | nil => exact absurd h1 hn
    | cons h2 r =>
      cases r with
      | nil => exact ⟨_, h1, h2⟩
      | cons h3 s =>
        exfalso
        simp only [Walk.length_cons] at hle <;> omega

theorem card_split (s : Finset V) (P : V → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun b => ¬ P b)).card = s.card := by
  first
  | exact Finset.filter_card_add_filter_neg_card_eq_card P
  | exact Finset.card_filter_add_card_filter_not P
  | exact Finset.filter_card_add_filter_neg_card_eq_card (s := s) P

theorem card_far {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (v : V) :
    (Finset.univ.filter (fun b => b ≠ v ∧ ¬ G.Adj v b)).card + (d + 1) = Fintype.card V := by
  have hN : (Finset.univ.filter (G.Adj v)).card = d := by
    have h := hreg v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter] at h
    exact h
  have hsplit := card_split (Finset.univ : Finset V) (fun b => b ≠ v ∧ ¬ G.Adj v b)
  have hB : Finset.univ.filter (fun b => ¬ (b ≠ v ∧ ¬ G.Adj v b))
      = insert v (Finset.univ.filter (G.Adj v)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : b = v
    · subst h
      simp
    · simp [h]
  have hv : v ∉ Finset.univ.filter (G.Adj v) := by simp
  rw [hB, Finset.card_insert_eq_ite, if_neg hv, hN, Finset.card_univ] at hsplit
  omega

theorem deg_in_far {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hg : G.girth = 5) (hd : G.diam = 2)
    (v w : V) (hwv : w ≠ v) (hnw : ¬ G.Adj v w) :
    ((Finset.univ.filter (G.Adj w)).filter (fun b => b ≠ v ∧ ¬ G.Adj v b)).card + 1 = k := by
  have hN : (Finset.univ.filter (G.Adj w)).card = k := by
    have h := hreg w
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter] at h
    exact h
  obtain ⟨c, hwc, hcv⟩ := common_nbr_of_diam hd hwv (fun h => hnw h.symm)
  have hsplit := card_split (Finset.univ.filter (G.Adj w)) (fun b => b ≠ v ∧ ¬ G.Adj v b)
  have hB : (Finset.univ.filter (G.Adj w)).filter (fun b => ¬ (b ≠ v ∧ ¬ G.Adj v b))
      = {c} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hwb, hb⟩
      have hvb : G.Adj v b := by
        by_contra h
        apply hb
        refine ⟨?_, h⟩
        rintro rfl
        exact hnw hwb.symm
      exact c4_free_of_girth hg hwv hwb hvb hwc hcv.symm
    · rintro rfl
      exact ⟨hwc, fun h => h.2 hcv.symm⟩
  rw [hB, Finset.card_singleton, hN] at hsplit
  omega

theorem degree_comap_subtype {G : SimpleGraph V} [DecidableRel G.Adj] (P : V → Prop)
    [DecidablePred P] [DecidableRel (G.comap (Subtype.val : Subtype P → V)).Adj]
    (x : Subtype P) :
    (G.comap (Subtype.val : Subtype P → V)).degree x =
      ((Finset.univ.filter (G.Adj x.1)).filter P).card := by
  rw [← card_neighborFinset_eq_degree]
  first
  | (rw [← Finset.card_subtype]
     congr 1
     ext y
     simp [Finset.mem_subtype])
  | (rw [← Finset.card_map (Function.Embedding.subtype P)]
     congr 1
     ext y
     simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_neighborFinset,
       comap_adj, Finset.mem_filter, Finset.mem_univ, true_and]
     constructor
     · rintro ⟨z, hz, rfl⟩
       exact ⟨hz, z.2⟩
     · rintro ⟨hy, hP⟩
       exact ⟨⟨y, hP⟩, hy, rfl⟩)

theorem far_graph {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {k : ℕ}
    (hreg : G.IsRegularOfDegree (k + 1)) (hg : G.girth = 5) (hd : G.diam = 2) (v : V) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Fintype.card W + (k + 2) = Fintype.card V ∧ H.IsRegularOfDegree k ∧
      (∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj a c) ∧
      (∀ a b c d : W, a ≠ b → H.Adj a c → H.Adj b c → H.Adj a d → H.Adj b d → c = d) := by
  letI hdec : DecidableRel
      (G.comap (Subtype.val : {b : V // b ≠ v ∧ ¬ G.Adj v b} → V)).Adj :=
    fun x y => (inferInstance : Decidable (G.Adj x.1 y.1))
  refine ⟨{b : V // b ≠ v ∧ ¬ G.Adj v b}, inferInstance, G.comap Subtype.val, hdec,
    ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_subtype]
    have := card_far hreg v
    omega
  · intro x
    have h1 := degree_comap_subtype (G := G) (fun b => b ≠ v ∧ ¬ G.Adj v b) x
    have h2 := deg_in_far hreg hg hd v x.1 x.2.1 x.2.2
    rw [h1]
    omega
  · intro a b c h1 h2 h3
    exact tri_free_of_girth (a := a.1) (b := b.1) (c := c.1) hg h1 h2 h3
  · intro a b c d hab h1 h2 h3 h4
    exact Subtype.ext (c4_free_of_girth (a := a.1) (b := b.1) (c := c.1) (d := d.1) hg
      (fun h => hab (Subtype.ext h)) h1 h2 h3 h4)

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, hd⟩
  obtain ⟨W, hW, H, hH, hcard, hreg', htri, hc4⟩ := far_graph (k := 56) hreg hg hd 0
  refine ⟨W, hW, H, hH, ?_, hreg', htri, hc4⟩
  rw [Fintype.card_fin] at hcard
  omega
