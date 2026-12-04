-- @@ Hyp
/-- Moore graph of degree 57: a graph on 3250 vertices, regular of degree 57,
with girth 5 and diameter 2. -/
def Hypothesis : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 57 ∧ G.girth = 5 ∧ G.diam = 2

-- @@ Stmt
/-- A graph on 3250 vertices with 92625 edges containing no triangle and no 4-cycle. -/
def Result : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
    G.edgeFinset.card = 92625 ∧
    (∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → G.Adj c a → False) ∧
    (∀ u w₁ v w₂ : Fin 3250, u ≠ v → w₁ ≠ w₂ →
      G.Adj u w₁ → G.Adj w₁ v → G.Adj v w₂ → G.Adj w₂ u → False)

-- @@ Proof
open SimpleGraph

lemma five_le_of_cycle {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5) {a : V}
    (W : G.Walk a a) (hW : W.IsCycle) : 5 ≤ W.length := by
  have hle := SimpleGraph.girth_le_length hW
  rw [hg] at hle
  exact_mod_cast hle

lemma tri_cycle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
  have e1 : a ≠ b := hab.ne
  have e2 : b ≠ c := hbc.ne
  have e3 : c ≠ a := hca.ne
  have e1' : b ≠ a := e1.symm
  have e2' : c ≠ b := e2.symm
  have e3' : a ≠ c := e3.symm
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.IsPath.nil, Sym2.eq_iff,
    e1, e2, e3, e1', e2', e3']

lemma quad_cycle {V : Type*} {G : SimpleGraph V} {u w₁ v w₂ : V}
    (huv : u ≠ v) (hw : w₁ ≠ w₂)
    (h1 : G.Adj u w₁) (h2 : G.Adj w₁ v) (h3 : G.Adj v w₂) (h4 : G.Adj w₂ u) :
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))).IsCycle := by
  have e1 : u ≠ w₁ := h1.ne
  have e2 : w₁ ≠ v := h2.ne
  have e3 : v ≠ w₂ := h3.ne
  have e4 : w₂ ≠ u := h4.ne
  have e1' : w₁ ≠ u := e1.symm
  have e2' : v ≠ w₁ := e2.symm
  have e3' : w₂ ≠ v := e3.symm
  have e4' : u ≠ w₂ := e4.symm
  have huv' : v ≠ u := huv.symm
  have hw' : w₂ ≠ w₁ := hw.symm
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.IsPath.nil, Sym2.eq_iff,
    e1, e2, e3, e4, e1', e2', e3', e4', huv, huv', hw, hw']

theorem main : Hypothesis → Result := by
  rintro ⟨G, hd, hreg, hg, -⟩
  refine ⟨G, hd, ?_, ?_, ?_⟩
  · have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : ∑ v, G.degree v = 3250 * 57 := by
      simp [hreg.degree_eq]
    omega
  · intro a b c hab hbc hca
    have := five_le_of_cycle hg _ (tri_cycle hab hbc hca)
    simp at this
  · intro u w₁ v w₂ huv hw h1 h2 h3 h4
    have := five_le_of_cycle hg _ (quad_cycle huv hw h1 h2 h3 h4)
    simp at this
