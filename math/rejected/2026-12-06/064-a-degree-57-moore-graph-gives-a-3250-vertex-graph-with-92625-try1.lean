-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A graph on 3250 vertices with 92625 edges, with no triangle, and in which
any two distinct vertices have at most one common neighbour (so no 4-cycle). -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.edgeFinset.card = 92625 ∧
    (∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    ∀ u v : Fin 3250, u ≠ v →
      (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1

-- @@ Proof
open SimpleGraph

lemma no_triangle_of_girth {V : Type*} {G : SimpleGraph V} (h : G.girth = 5)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have h1 := G.ne_of_adj hab
  have h2 := G.ne_of_adj hbc
  have h3 := G.ne_of_adj hca
  have hw : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
    simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Sym2.eq_iff,
      h1, h2, h3, h1.symm, h2.symm, h3.symm]
    all_goals aesop
  have h5 := G.girth_le_length hw
  have hl : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).length = 3 := rfl
  rw [hl, h] at h5
  omega

lemma common_nbr_le_one_of_girth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.girth = 5)
    {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx hy
  by_contra hxy
  obtain ⟨hux, hvx⟩ := hx
  obtain ⟨huy, hvy⟩ := hy
  have h1 := G.ne_of_adj hux
  have h2 := G.ne_of_adj hvx
  have h3 := G.ne_of_adj huy
  have h4 := G.ne_of_adj hvy
  have hw : (Walk.cons hux (Walk.cons hvx.symm
      (Walk.cons hvy (Walk.cons huy.symm Walk.nil)))).IsCycle := by
    simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Sym2.eq_iff,
      h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm, huv, huv.symm,
      hxy, Ne.symm hxy]
    all_goals aesop
  have h5 := G.girth_le_length hw
  have hl : (Walk.cons hux (Walk.cons hvx.symm
      (Walk.cons hvy (Walk.cons huy.symm Walk.nil)))).length = 4 := rfl
  rw [hl, h] at h5
  omega

theorem main : Hypothesis → Result := by
  rintro ⟨G, inst, hreg, hgirth, _hdiam⟩
  refine ⟨G, inst, ?_, ?_, ?_⟩
  · have hd : ∀ v, G.degree v = 57 := hreg
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    omega
  · intro a b c hab hbc hca
    exact no_triangle_of_girth hgirth hab hbc hca
  · intro u v huv
    exact common_nbr_le_one_of_girth hgirth huv
