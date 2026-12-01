-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A 56-regular simple graph of girth at least 5 on exactly 3192 vertices: every vertex has
56 neighbours, there are no triangles, and two distinct vertices never share two different
common neighbours (no 4-cycles). -/
def Result : Prop :=
  ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
    Fintype.card V = 3192 ∧
    (∀ a, Nat.card {b // H.Adj a b} = 56) ∧
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj a c) ∧
    (∀ a b c d, a ≠ b → H.Adj a c → H.Adj c b → H.Adj a d → H.Adj d b → c = d)

-- @@ Proof
theorem girth_le_of_isCycle {V : Type*} {G : SimpleGraph V} {a : V} (w : G.Walk a a)
    (hw : w.IsCycle) : G.girth ≤ w.length := by
  first
  | exact SimpleGraph.girth_le_length hw
  | exact G.girth_le_length hw
  | (have h := SimpleGraph.egirth_le_length hw; rw [SimpleGraph.girth];
     exact ENat.toNat_le_of_le_coe h)

theorem tri_free {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) (a b c : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : a ≠ c := hac.ne
  have hw : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hac.symm SimpleGraph.Walk.nil)) : G.Walk a a).IsCycle := by
    first
    | simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff, Sym2.eq_iff,
        h1, h2, h3, h1.symm, h2.symm, h3.symm]
    | (rw [SimpleGraph.Walk.isCycle_def];
       simp [SimpleGraph.Walk.isTrail_def, Sym2.eq_iff, h1, h2, h3, h1.symm, h2.symm, h3.symm])
  have := girth_le_of_isCycle _ hw
  rw [hg] at this
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

theorem c4_free {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) (a b c d : V)
    (hab : a ≠ b) (hac : G.Adj a c) (hcb : G.Adj c b) (had : G.Adj a d) (hdb : G.Adj d b) :
    c = d := by
  by_contra hcd
  have e1 : a ≠ c := hac.ne
  have e2 : c ≠ b := hcb.ne
  have e3 : a ≠ d := had.ne
  have e4 : d ≠ b := hdb.ne
  have hw : (SimpleGraph.Walk.cons hac (SimpleGraph.Walk.cons hcb
      (SimpleGraph.Walk.cons hdb.symm (SimpleGraph.Walk.cons had.symm SimpleGraph.Walk.nil))) :
        G.Walk a a).IsCycle := by
    first
    | simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff, Sym2.eq_iff,
        hab, hcd, e1, e2, e3, e4, Ne.symm hab, Ne.symm hcd, e1.symm, e2.symm, e3.symm, e4.symm]
    | (rw [SimpleGraph.Walk.isCycle_def];
       simp [SimpleGraph.Walk.isTrail_def, Sym2.eq_iff,
        hab, hcd, e1, e2, e3, e4, Ne.symm hab, Ne.symm hcd, e1.symm, e2.symm, e3.symm, e4.symm])
  have := girth_le_of_isCycle _ hw
  rw [hg] at this
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  omega

theorem exists_common_nbr {V : Type*} {G : SimpleGraph V} (hd : G.diam = 2) (u w : V)
    (huw : u ≠ w) (hn : ¬ G.Adj u w) : ∃ y, G.Adj u y ∧ G.Adj y w := by
  have hne : G.ediam ≠ ⊤ := by
    intro h
    first
    | (simp [SimpleGraph.diam, h] at hd)
    | (rw [SimpleGraph.diam_eq_zero_of_ediam_eq_top h] at hd; omega)
  have hle : G.dist u w ≤ G.diam := SimpleGraph.dist_le_diam hne
  rw [hd] at hle
  have hed : G.edist u w ≠ ⊤ := ne_top_of_le_ne_top hne SimpleGraph.edist_le_ediam
  have hr : G.Reachable u w := by
    first
    | exact SimpleGraph.edist_ne_top_iff_reachable.mp hed
    | exact SimpleGraph.reachable_of_edist_ne_top hed
    | (by_contra hc; exact hed (SimpleGraph.edist_eq_top_of_not_reachable hc))
  obtain ⟨p, hp⟩ : ∃ p : G.Walk u w, p.length = G.dist u w := by
    first
    | exact hr.exists_walk_length_eq_dist
    | exact hr.exists_walk_of_dist
  cases p with
  | nil => exact absurd rfl huw
  | cons h1 p =>
    cases p with
    | nil => exact absurd h1 hn
    | cons h2 p =>
      cases p with
      | nil => exact ⟨_, h1, h2⟩
      | cons h3 p =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hg, hd⟩
  obtain ⟨v, -⟩ : ∃ v : Fin 3250, True := ⟨0, trivial⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin 3250), T = insert v (G.neighborFinset v) := ⟨_, rfl⟩
  have hTc : T.card = 58 := by
    have hv : v ∉ G.neighborFinset v := by simp
    rw [hT]
    first
    | rw [Finset.card_insert_of_notMem hv, G.card_neighborFinset_eq_degree, hreg v]
    | rw [Finset.card_insert_of_not_mem hv, G.card_neighborFinset_eq_degree, hreg v]
  have key : ∀ x, x ∉ T → ((G.neighborFinset x).filter (fun y => y ∉ T)).card = 56 := by
    intro x hx
    have hx' : x ≠ v ∧ ¬ G.Adj v x := by
      rw [hT, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx
      exact not_or.mp hx
    obtain ⟨y0, hvy0, hy0x⟩ := exists_common_nbr hd v x (Ne.symm hx'.1) hx'.2
    have h1 : ((G.neighborFinset x).filter (fun y => y ∈ T)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨y0, ?_⟩
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton, hT,
        Finset.mem_insert]
      constructor
      · rintro ⟨hxy, rfl | hvy⟩
        · exact absurd hxy.symm hx'.2
        · exact c4_free hg v x y y0 (Ne.symm hx'.1) hvy hxy.symm hvy0 hy0x
      · rintro rfl
        exact ⟨hy0x.symm, Or.inr hvy0⟩
    have hsum : ((G.neighborFinset x).filter (fun y => y ∈ T)).card
        + ((G.neighborFinset x).filter (fun y => y ∉ T)).card = (G.neighborFinset x).card := by
      first
      | exact Finset.filter_card_add_filter_neg_card_eq_card _
      | exact Finset.card_filter_add_card_filter_not _
      | rw [Finset.filter_card_add_filter_neg_card_eq_card]
    rw [h1, G.card_neighborFinset_eq_degree, hreg x] at hsum
    omega
  refine ⟨{x // x ∈ Tᶜ}, inferInstance, G.comap Subtype.val, ?_, ?_, ?_, ?_⟩
  · simp [Finset.card_compl, hTc]
  · intro a
    have hx : a.1 ∉ T := Finset.mem_compl.mp a.2
    have eqv : {b : {x // x ∈ Tᶜ} // (G.comap Subtype.val).Adj a b} ≃
        {y // y ∈ (G.neighborFinset a.1).filter (fun y => y ∉ T)} :=
      { toFun := fun b => ⟨b.1.1, Finset.mem_filter.mpr
            ⟨by simpa using b.2, Finset.mem_compl.mp b.1.2⟩⟩
        invFun := fun y => ⟨⟨y.1, Finset.mem_compl.mpr (Finset.mem_filter.mp y.2).2⟩,
            by simpa using (Finset.mem_filter.mp y.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eqv]
    first
    | (rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact key _ hx)
    | simpa using key _ hx
  · intro a b c h1 h2 h3
    exact tri_free hg a.1 b.1 c.1 h1 h2 h3
  · intro a b c d hab h1 h2 h3 h4
    exact Subtype.ext (c4_free hg a.1 b.1 c.1 d.1 (fun h => hab (Subtype.ext h)) h1 h2 h3 h4)
