-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A graph with no triangles in which two distinct vertices never have two different
common neighbours; equivalently, a graph containing no 3-cycle and no 4-cycle. -/
def NoC3C4 {V : Type*} (G : SimpleGraph V) : Prop :=
  (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
  (∀ u v w₁ w₂ : V, u ≠ v → G.Adj u w₁ → G.Adj w₁ v → G.Adj u w₂ → G.Adj w₂ v → w₁ = w₂)

/-- There is a graph on 3250 vertices with 92625 edges containing no 3-cycle and no 4-cycle. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    NoC3C4 G ∧ G.edgeFinset.card = 92625

-- @@ Proof
lemma five_le_length_of_girth {V : Type*} {G : SimpleGraph V} (h : G.girth = 5) {a : V}
    (w : G.Walk a a) (hw : w.IsCycle) : 5 ≤ w.length := by
  have h1 : ((5 : ℕ) : ℕ∞) ≤ G.egirth := by
    have h0 := SimpleGraph.natCast_girth_le_egirth (G := G)
    rw [h] at h0
    exact h0
  have h2 := (SimpleGraph.le_egirth (G := G)).mp h1 a w hw
  exact_mod_cast h2

lemma no_triangle_of_girth {V : Type*} {G : SimpleGraph V} (h : G.girth = 5)
    (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have e1 : a ≠ b := hab.ne
  have e2 : b ≠ c := hbc.ne
  have e3 : c ≠ a := hca.ne
  have hw : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil)) : G.Walk a a).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff,
      e1, e2, e3, e1.symm, e2.symm, e3.symm]
    all_goals tauto
  have hl := five_le_length_of_girth h _ hw
  simp at hl

lemma no_square_of_girth {V : Type*} {G : SimpleGraph V} (h : G.girth = 5)
    (u v w₁ w₂ : V) (huv : u ≠ v) (h1 : G.Adj u w₁) (h2 : G.Adj w₁ v)
    (h3 : G.Adj u w₂) (h4 : G.Adj w₂ v) : w₁ = w₂ := by
  by_contra hne
  have e1 : u ≠ w₁ := h1.ne
  have e2 : w₁ ≠ v := h2.ne
  have e3 : u ≠ w₂ := h3.ne
  have e4 : w₂ ≠ v := h4.ne
  have hne' : w₂ ≠ w₁ := fun hh => hne hh.symm
  have hw : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
      (SimpleGraph.Walk.cons h4.symm (SimpleGraph.Walk.cons h3.symm SimpleGraph.Walk.nil))) :
      G.Walk u u).IsCycle := by
    simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.IsPath.nil, Sym2.eq_iff,
      e1, e2, e3, e4, e1.symm, e2.symm, e3.symm, e4.symm, huv, huv.symm, hne, hne']
    all_goals tauto
  have hl := five_le_length_of_girth h _ hw
  simp at hl

theorem main : Hypothesis → Result := by
  intro hH
  obtain ⟨G, hdec, hreg, hg, -⟩ := hH
  refine ⟨G, hdec, ?_, ?_⟩
  · unfold NoC3C4
    refine ⟨?_, ?_⟩
    · intro a b c hab hbc hca
      exact no_triangle_of_girth hg a b c hab hbc hca
    · intro u v w₁ w₂ huv h1 h2 h3 h4
      exact no_square_of_girth hg u v w₁ w₂ huv h1 h2 h3 h4
  · have hdeg : ∀ v, G.degree v = 57 := fun v => hreg v
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G)
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    omega
